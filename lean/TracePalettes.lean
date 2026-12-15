module

public import Mathlib.Order.WellFoundedSet
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Data.Set.Finite.Powerset
public import Mathlib.Data.Set.Finite.Range

/-!
# Unbounded trace palettes on finite stars

We take iterated ultrafilter limits, with the alphabet size always chosen last.
Only two compatible finite tuples need be realized. The proof therefore does
not require a simultaneous infinite Ramsey theorem for unbounded arities.
-/

@[expose] public section
open Filter

namespace TracePalettes

variable {C : Type} {n k : ℕ}

/-- The full color trace, including the empty prefix. -/
def trace {A : Type} (c : List A → C) (x : List A) : List C :=
  x.inits.map c

/-- All the languages between the singleton empty word and the words of length ≤ 1. -/
def Stars (k : ℕ) : Set (Set (List (Fin k))) :=
  {L | [] ∈ L ∧ ∀ w ∈ L, w.length ≤ 1}

/-- Every strict inclusion must be witnessed on the smaller language. -/
def Distinguishes {A : Type} (S : Set (Set (List A)))
    (c : Set (List A) → List A → C) : Prop :=
  ∀ L ∈ S, ∀ M ∈ S, L ⊂ M → ∃ x ∈ L, trace (c L) x ≠ trace (c M) x

/-- An iterated quantifier over n letters and then the size of the alphabet. -/
def Many : ℕ → (List ℕ → ℕ → Prop) → Prop
  | 0, P => ∀ᶠ k in hyperfilter ℕ, P [] k
  | n+1, P => ∀ᶠ x in hyperfilter ℕ, Many n (fun xs k => P (x :: xs) k)

theorem many_choose {B : Type} {s : Set B} (hs : s.Finite) (n : ℕ)
    (P : B → List ℕ → ℕ → Prop)
    (h : ∀ xs : List ℕ, xs.length = n → ∀ᶠ k in hyperfilter ℕ, ∃ b ∈ s, P b xs k) :
    ∃ b ∈ s, Many n (P b) := by
  induction n generalizing P with
  | zero =>
    simp only [Many]
    exact (Ultrafilter.eventually_exists_mem_iff hs).mp (h [] rfl)
  | succ n ih =>
    simp only [Many]
    apply (Ultrafilter.eventually_exists_mem_iff hs).mp
    exact Eventually.of_forall fun x =>
      ih (fun b xs k => P b (x :: xs) k) fun xs hx => h (x :: xs) (by simp [hx])

theorem words_finite (C : Type) [Finite C] (n : ℕ) :
    {w : List C | w.length = n}.Finite := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply ((Set.finite_univ (α := C)).prod ih |>.image
      (fun p : C × List C => p.1 :: p.2)).subset
    rintro (_ | ⟨a, w⟩) h
    · simp at h
    · exact ⟨(a, w), ⟨Set.mem_univ _, by simpa using h⟩, rfl⟩

/-- Tags are compared by equality and words by subsequence. -/
theorem good_pair [Finite C] (p : ℕ → C × List C) :
    ∃ i j, i < j ∧ (p i).1 = (p j).1 ∧ List.SublistForall₂ Eq (p i).2 (p j).2 := by
  have h : WellQuasiOrdered (@Eq C) := Finite.wellQuasiOrdered _
  have hl : WellQuasiOrdered (List.SublistForall₂ (@Eq C)) := by
    have hw := Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂
      Eq (Set.partiallyWellOrderedOn_univ_iff.mpr h)
    exact fun f => hw.exists_lt (f := f) (by simp)
  exact h.prod hl p

private theorem later (b : ℕ) : ∀ᶠ x in hyperfilter ℕ, b < x :=
  (eventually_gt_atTop b).filter_mono Nat.hyperfilter_le_atTop

theorem realize_one (n b : ℕ) (P : List ℕ → ℕ → Prop) (hp : Many n P) :
    ∃ xs : List ℕ, xs.length = n ∧ xs.Nodup ∧ (∀ x ∈ xs, b < x) ∧
      ∀ᶠ k in hyperfilter ℕ, P xs k := by
  induction n generalizing b P with
  | zero => exact ⟨[], rfl, .nil, by simp, hp⟩
  | succ n ih =>
    rw [Many] at hp
    obtain ⟨x, hx, h⟩ := ((later b).and hp).exists
    obtain ⟨ys, hl, hd, hy, he⟩ := ih x _ h
    have hn : x ∉ ys := fun hm => lt_irrefl x (hy x hm)
    exact ⟨x :: ys, by simp [hl], List.nodup_cons.mpr ⟨hn, hd⟩,
      by simpa using And.intro hx (show ∀ y ∈ ys, b < y from
        fun y hmem => hx.trans (hy y hmem)), he⟩

/-- Realize a prescribed embedding, including equality at every retained coordinate. -/
theorem realize_pair {u v : List C} (e : List.SublistForall₂ Eq u v)
    (b : ℕ) (P Q : List ℕ → ℕ → Prop) (hp : Many u.length P) (hq : Many v.length Q) :
    ∃ xs ys : List ℕ, xs.length = u.length ∧ ys.length = v.length ∧
      xs.Sublist ys ∧ ys.Nodup ∧ (∀ y ∈ ys, b < y) ∧
      (∀ᶠ k in hyperfilter ℕ, P xs k ∧ Q ys k) ∧
      ∀ f g : ℕ → C, xs.map f = u → ys.map g = v → ∀ x ∈ xs, f x = g x := by
  induction e generalizing b P Q with
  | @nil v =>
    obtain ⟨ys, hl, hd, hy, he⟩ := realize_one _ b Q hq
    rw [List.length_nil, Many] at hp
    exact ⟨[], ys, rfl, hl, List.nil_sublist _, hd, hy, hp.and he, by simp⟩
  | @cons a a' u v haa _ ih =>
    subst a'
    rw [List.length_cons, Many] at hp hq
    obtain ⟨x, hx, hpx, hqx⟩ := ((later b).and (hp.and hq)).exists
    obtain ⟨xs, ys, hl, hr, hs, hd, hy, he, ha⟩ := ih x _ _ hpx hqx
    have hn : x ∉ ys := fun hm => lt_irrefl x (hy x hm)
    refine ⟨x :: xs, x :: ys, by simp [hl], by simp [hr], hs.cons_cons _,
      List.nodup_cons.mpr ⟨hn, hd⟩, ?_, he, ?_⟩
    · simp only [List.forall_mem_cons]
      exact ⟨hx, fun y hmem => hx.trans (hy y hmem)⟩
    · simp only [List.map_cons, List.cons.injEq, List.forall_mem_cons]
      exact fun f g hf hg => ⟨hf.1.trans hg.1.symm, ha f g hf.2 hg.2⟩
  | @cons_right a u v _ ih =>
    rw [List.length_cons, Many] at hq
    obtain ⟨x, hx, hqx⟩ := ((later b).and hq).exists
    obtain ⟨xs, ys, hl, hr, hs, hd, hy, he, ha⟩ := ih x _ _ hp hqx
    have hn : x ∉ ys := fun hm => lt_irrefl x (hy x hm)
    refine ⟨xs, x :: ys, hl, by simp [hr], hs.cons _, List.nodup_cons.mpr ⟨hn, hd⟩,
      ?_, he, ?_⟩
    · simp only [List.forall_mem_cons]
      exact ⟨hx, fun y hmem => hx.trans (hy y hmem)⟩
    · simp only [List.map_cons, List.cons.injEq]
      exact fun f g hf hg => ha f g hf hg.2

private theorem member_bound {y : ℕ} {ys : List ℕ} (h : y ∈ ys) : y ≤ ys.sum := by
  induction ys with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | hm
    · exact Nat.le_add_right _ _
    · exact (ih hm).trans (Nat.le_add_left _ _)

/-- For an arbitrary array of observations there is a collision on nested lists
of distinct letters, with every letter smaller than the last parameter. -/
theorem collision [Finite C] (r : ℕ → List ℕ → C) (a : ℕ → List ℕ → ℕ → C) :
    ∃ k : ℕ, ∃ xs ys : List ℕ, xs.length < ys.length ∧ xs ⊆ ys ∧ ys.Nodup ∧
      (∀ y ∈ ys, y < k) ∧ r k xs = r k ys ∧ ∀ x ∈ xs, a k xs x = a k ys x := by
  let S (n : ℕ) := (Set.univ : Set C) ×ˢ {w : List C | w.length = n}
  have h (n : ℕ) : ∃ p ∈ S n, Many n (fun xs k =>
      r k xs = p.1 ∧ xs.map (a k xs) = p.2) := by
    apply many_choose (Set.finite_univ.prod (words_finite C n))
    intro xs hx
    exact Eventually.of_forall fun k => ⟨(r k xs, xs.map (a k xs)),
      ⟨Set.mem_univ _, by simpa using hx⟩, rfl, rfl⟩
  choose p hm he using h
  have hl (i : ℕ) : (p i).2.length = i := (hm i).2
  obtain ⟨i, j, hij, hr, hsub⟩ := good_pair p
  have HE (n : ℕ) : Many (p n).2.length (fun xs k =>
      r k xs = (p n).1 ∧ xs.map (a k xs) = (p n).2) := by
    rw [hl]
    exact he n
  obtain ⟨xs, ys, hxs, hys, hs, hd, _, ht, ha⟩ :=
    realize_pair hsub 0 _ _ (HE i) (HE j)
  obtain ⟨k, hk, ⟨hrx, hax⟩, hry, hay⟩ := ((later ys.sum).and ht).exists
  refine ⟨k, xs, ys, by rwa [hxs, hys, hl, hl], hs.subset, hd, ?_,
    hrx.trans (hr.trans hry.symm), ha _ _ hax hay⟩
  intro y hy
  exact lt_of_le_of_lt (member_bound hy) hk

/-- Finite alphabet, finite collection, finite languages. -/
theorem stars_finite (k : ℕ) : (Stars k).Finite := by
  apply ((Set.finite_range (fun a : Fin k => [a])).insert []).powerset.subset
  intro L hL
  change L ⊆ _
  intro w hw
  have h := hL.2 w hw
  match w with
  | [] => exact Set.mem_insert _ _
  | [a] => exact Set.mem_insert_of_mem _ ⟨a, rfl⟩
  | _ :: _ :: _ => simp at h

def star (k : ℕ) (xs : List ℕ) : Set (List (Fin k)) :=
  {w | w = [] ∨ ∃ a : Fin k, a.val ∈ xs ∧ w = [a]}

theorem star_mem (k : ℕ) (xs : List ℕ) : star k xs ∈ Stars k := by
  refine ⟨Or.inl rfl, ?_⟩
  rintro w (rfl | ⟨a, _, rfl⟩) <;> simp

theorem star_strict {xs ys : List ℕ} (hlt : xs.length < ys.length)
    (hs : xs ⊆ ys) (hd : ys.Nodup) (hb : ∀ y ∈ ys, y < k) :
    star k xs ⊂ star k ys := by
  refine ⟨?_, ?_⟩
  · rintro w (rfl | ⟨a, h, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨a, hs h, rfl⟩
  · intro back
    apply Nat.not_le.mpr hlt
    apply hd.length_le_of_subset
    intro y hy
    let a : Fin k := ⟨y, hb y hy⟩
    have ha : [a] ∈ star k xs := back (Or.inr ⟨a, hy, rfl⟩)
    rcases ha with he | ⟨d, hd', he⟩
    · cases he
    · have : a = d := List.cons.inj he |>.1
      subst d
      exact hd'

/-- No finite palette works for arbitrarily large finite alphabets. -/
theorem unbounded (C : Type) [Finite C] :
    ∃ N : ℕ, ∀ k ≥ N, ∀ c : Set (List (Fin k)) → List (Fin k) → C,
      ¬ Distinguishes (Stars k) c := by
  by_contra! h
  choose K hK c hc using h
  let r (n : ℕ) (xs : List ℕ) := c n (star (K n) xs) []
  let a (n : ℕ) (xs : List ℕ) (x : ℕ) :=
    if hx : x < K n then c n (star (K n) xs) [⟨x, hx⟩] else r n xs
  obtain ⟨n, xs, ys, hlt, hs, hd, hb, hr, ha⟩ := collision r a
  have hss : star (K n) xs ⊂ star (K n) ys :=
    star_strict hlt hs hd fun y hy => (hb y hy).trans_le (hK n)
  obtain ⟨w, hw, hn⟩ := hc n _ (star_mem _ _) _ (star_mem _ _) hss
  apply hn
  change c n (star (K n) xs) [] = c n (star (K n) ys) [] at hr
  rcases hw with rfl | ⟨d, hdx, rfl⟩
  · simpa [trace, List.inits] using hr
  · have hl : c n (star (K n) xs) [d] = c n (star (K n) ys) [d] := by
      simpa [a, d.isLt] using ha d.val hdx
    simp [trace, List.inits, hr, hl]

/-- In particular this answers the question about going beyond three. -/
theorem beyond_three :
    ∃ k : ℕ, 3 < k ∧ (Stars k).Finite ∧
      ∀ c : Set (List (Fin k)) → List (Fin k) → Fin 3, ¬ Distinguishes (Stars k) c := by
  obtain ⟨N, h⟩ := unbounded (Fin 3)
  exact ⟨N + 4, by omega, stars_finite _, h _ (by omega)⟩

end TracePalettes
