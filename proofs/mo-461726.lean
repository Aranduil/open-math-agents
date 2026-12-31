import OMAStatements.S_mo_461726

-- Source: Jeja, https://mathoverflow.net/questions/461726
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/99f2098de859a48bd80744b7a36c1f4b812ffba1/proofs/mo-461726.lean

/-!
Proof of the existence claim: an explicit witness.

The 8 points have integer coordinates. Orientation determinants are computed in the integers
and checked by the kernel; a lemma transfers them to the real plane. The 28 edges are coloured by
the table `q11` (the 5 classes are the 5 star forests).
-/

namespace OMA.P_mo_461726

open OMA.S_mo_461726

/-! ### Geometry: orientation determinant -/

/-- Twice the signed area of the triangle `A B C`. -/
def q0 (A B C : ℝ × ℝ) : ℝ := (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)

theorem q1 (A B C : ℝ × ℝ) (h : q0 A B C ≠ 0) :
    ¬ Collinear ℝ ({A, B, C} : Set (ℝ × ℝ)) := by
  intro hc
  have hA : A ∈ ({A, B, C} : Set (ℝ × ℝ)) := by simp
  rw [collinear_iff_of_mem hA] at hc
  obtain ⟨v, hv⟩ := hc
  obtain ⟨r, hr⟩ := hv B (by simp)
  obtain ⟨s, hs⟩ := hv C (by simp)
  apply h
  have br := congrArg Prod.fst hr
  have bi := congrArg Prod.snd hr
  have cr := congrArg Prod.fst hs
  have ci := congrArg Prod.snd hs
  simp at br bi cr ci
  unfold q0
  rw [show B.1 - A.1 = r * v.1 by linarith, show B.2 - A.2 = r * v.2 by linarith,
    show C.1 - A.1 = s * v.1 by linarith, show C.2 - A.2 = s * v.2 by linarith]
  ring

theorem q2 (A B C D : ℝ × ℝ) (s t : ℝ) (hst : s + t = 1) :
    q0 A B (s • C + t • D) = s * q0 A B C + t * q0 A B D := by
  have ht : t = 1 - s := by linarith
  subst ht
  simp only [q0, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem q3 (s t u v : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (h : 0 < u * v) :
    s * u + t * v ≠ 0 := by
  rcases lt_or_eq_of_le hs with hp | h0
  · intro hz
    have hpos := add_pos_of_pos_of_nonneg (mul_pos hp h) (mul_nonneg ht (mul_self_nonneg v))
    rw [← mul_assoc, ← mul_assoc, ← add_mul, hz, zero_mul] at hpos
    exact lt_irrefl _ hpos
  · have ht1 : t = 1 := by linarith
    have hv : v ≠ 0 := by intro hv; simp [hv] at h
    simpa [← h0, ht1] using hv

/-- If `C` and `D` lie strictly on the same side of the line `A B`, the segments `A B` and
`C D` are disjoint. -/
theorem q4 (A B C D : ℝ × ℝ) (h : 0 < q0 A B C * q0 A B D) :
    Disjoint (segment ℝ A B) (segment ℝ C D) := by
  rw [Set.disjoint_left]
  rintro z ⟨a, b, ha, hb, hab, rfl⟩ ⟨s, t, hs, ht, hst, hz⟩
  have e1 : q0 A B (a • A + b • B) = 0 := by
    rw [q2 A B A B a b hab]
    simp only [q0]
    ring
  have e2 := q2 A B C D s t hst
  rw [hz, e1] at e2
  exact q3 s t (q0 A B C) (q0 A B D) hs ht hst h e2.symm

/-! ### Integer points and the transfer to the real plane -/

/-- The integer point as a point of the real plane. -/
def q5 (z : ℤ × ℤ) : ℝ × ℝ := ((z.1 : ℝ), (z.2 : ℝ))

/-- The orientation determinant over the integers. -/
def q6 (A B C : ℤ × ℤ) : ℤ := (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)

theorem q7 (A B C : ℤ × ℤ) :
    q0 (q5 A) (q5 B) (q5 C) = (q6 A B C : ℝ) := by
  simp only [q0, q5, q6]
  push_cast
  ring

/-! ### The witness -/

def q8 : List (ℤ × ℤ) :=
  [(49, 9), (52, 19), (11, 40), (54, 0), (31, 26), (24, 33), (38, 18), (7, 43)]

def q9 (i : Fin 8) : ℤ × ℤ := q8.getD i.val (0, 0)

/-- The 8 points in the real plane. -/
def q10 (i : Fin 8) : ℝ × ℝ := q5 (q9 i)

/-- Symmetric table of the colour (class number) of each edge; the diagonal is not used. -/
def q11 : List (List ℕ) :=
  [[0, 0, 1, 1, 4, 3, 2, 1],
   [0, 0, 0, 3, 4, 1, 2, 0],
   [1, 0, 0, 4, 3, 4, 2, 4],
   [1, 3, 4, 0, 0, 0, 0, 2],
   [4, 4, 3, 0, 0, 1, 4, 2],
   [3, 1, 4, 0, 1, 0, 1, 2],
   [2, 2, 2, 0, 4, 1, 0, 3],
   [1, 0, 4, 2, 2, 2, 3, 0]]

def q12 (i j : Fin 8) : ℕ := (q11.getD i.val []).getD j.val 0

def q13 (i j : Fin 8) : Fin 5 := ⟨q12 i j % 5, Nat.mod_lt _ (by norm_num)⟩

/-! ### Finite checks, run by the kernel -/

theorem q14 : ∀ i j : Fin 8, q13 i j = q13 j i := by decide +kernel

theorem q15 : ∀ i j k : Fin 8, i ≠ j → i ≠ k → j ≠ k →
    q6 (q9 i) (q9 j) (q9 k) ≠ 0 := by decide +kernel

theorem q16 : ∀ u w : Fin 8, u ≠ w →
    (∀ x : Fin 8, x ≠ u → q13 u x = q13 u w → x = w) ∨
    (∀ x : Fin 8, x ≠ w → q13 w x = q13 u w → x = u) := by decide +kernel

theorem q17 : ∀ a b c d : Fin 8, a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    q13 a b = q13 c d →
    0 < q6 (q9 a) (q9 b) (q9 c) * q6 (q9 a) (q9 b) (q9 d) ∨
    0 < q6 (q9 c) (q9 d) (q9 a) * q6 (q9 c) (q9 d) (q9 b) := by decide +kernel

/-! ### The graphs of the five classes -/

def q18 (k : Fin 5) : SimpleGraph (Fin 8) := SimpleGraph.fromRel (fun i j => q13 i j = k)

theorem q19 (k : Fin 5) (i j : Fin 8) : (q18 k).Adj i j ↔ i ≠ j ∧ q13 i j = k := by
  unfold q18
  rw [SimpleGraph.fromRel_adj]
  simp only [q14 j i, or_self]

theorem q20 (i j : Fin 8) (h : i ≠ j) : ∃! k, (q18 k).Adj i j :=
  ⟨q13 i j, (q19 _ _ _).2 ⟨h, rfl⟩, fun _ hk => ((q19 _ _ _).1 hk).2.symm⟩

theorem q21 : GeneralPosition q10 := by
  intro i j k hij hik hjk
  apply q1
  unfold q10
  rw [q7]
  exact Int.cast_ne_zero.mpr (q15 i j k hij hik hjk)

/-- One transfer lemma covers either choice of the separating line. -/
private theorem separated (a b c d : Fin 8)
    (h : 0 < q6 (q9 a) (q9 b) (q9 c) * q6 (q9 a) (q9 b) (q9 d)) :
    Disjoint (segment ℝ (q10 a) (q10 b)) (segment ℝ (q10 c) (q10 d)) := by
  apply q4
  unfold q10
  rw [q7, q7, ← Int.cast_mul]
  exact_mod_cast h

theorem q22 (k : Fin 5) : IsPlane q10 (q18 k) := by
  intro a b c d hab hcd hac had hbc hbd
  rw [q19] at hab hcd
  have hk : q13 a b = q13 c d := hab.2.trans hcd.2.symm
  rcases q17 a b c d hab.1 hcd.1 hac had hbc hbd hk with h | h
  · exact separated a b c d h
  · exact (separated c d a b h).symm

/-! ### Star forests: every edge has an endpoint whose only neighbour is the other endpoint -/

theorem q23 (H : SimpleGraph (Fin 8)) (S : Fin 8 → Prop)
    (hS : ∀ a b, S a → H.Adj a b → S b) :
    ∀ {a b : Fin 8}, H.Walk a b → S a → S b := by
  intro a b p
  induction p with
  | nil => exact id
  | cons h p ih => exact fun ha => ih (hS _ _ ha h)

theorem q24 (H : SimpleGraph (Fin 8))
    (hleaf : ∀ u w, H.Adj u w → (∀ x, H.Adj u x → x = w) ∨ (∀ x, H.Adj w x → x = u)) :
    IsStarForest H := by
  -- Every neighbour of a vertex with a leaf neighbour must itself be a leaf.
  have centre {c y : Fin 8} (hy : H.Adj c y) (leaf : ∀ t, H.Adj y t → t = c) :
      ∀ z, H.Adj c z → ∀ t, H.Adj z t → t = c := by
    intro z hz t hzt
    rcases hleaf c z hz with hc | h
    · rw [← hc y hy] at hzt
      exact leaf t hzt
    · exact h t hzt
  intro C
  refine SimpleGraph.ConnectedComponent.ind (fun x => ?_) C
  have key : ∃ c, H.Reachable x c ∧ (x = c ∨ H.Adj c x) ∧
      ∀ z, H.Adj c z → ∀ t, H.Adj z t → t = c := by
    by_cases hx : ∃ y, H.Adj x y
    · obtain ⟨y, hy⟩ := hx
      rcases hleaf x y hy with h1 | h2
      · exact ⟨y, hy.reachable, Or.inr hy.symm, centre hy.symm h1⟩
      · exact ⟨x, SimpleGraph.Reachable.refl x, Or.inl rfl, centre hy h2⟩
    · rw [not_exists] at hx
      exact ⟨x, SimpleGraph.Reachable.refl x, Or.inl rfl, fun z hz => absurd hz (hx z)⟩
  obtain ⟨c, hxc, hxc2, hc⟩ := key
  have hS : ∀ a b, (a = c ∨ H.Adj c a) → H.Adj a b → (b = c ∨ H.Adj c b) := by
    intro a b ha hab
    rcases ha with ha | ha
    · rw [ha] at hab
      exact Or.inr hab
    · exact Or.inl (hc a ha b hab)
  refine ⟨c, ?_, ?_⟩
  · exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).2
      (SimpleGraph.ConnectedComponent.eq.2 hxc.symm)
  · intro u hu w _ huw
    have hu' : H.Reachable x u :=
      (SimpleGraph.ConnectedComponent.eq.1 ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).1 hu)).symm
    obtain ⟨p⟩ := hu'
    have hmem : u = c ∨ H.Adj c u := q23 H (fun u => u = c ∨ H.Adj c u) hS p hxc2
    rcases hmem with h | h
    · exact Or.inl h
    · exact Or.inr (hc u h w huw)

theorem q25 (k : Fin 5) : IsStarForest (q18 k) := by
  apply q24
  intro u w huw
  rw [q19] at huw
  have leaf (a b : Fin 8) (h : ∀ x, x ≠ a → q13 a x = q13 u w → x = b) :
      ∀ x, (q18 k).Adj a x → x = b := by
    intro x hx
    rw [q19] at hx
    exact h x hx.1.symm (hx.2.trans huw.2.symm)
  exact (q16 u w huw.1).imp (leaf u w) (leaf w u)

end OMA.P_mo_461726

theorem OMA.solution : type_of% @OMA.S_mo_461726.main :=
  ⟨OMA.P_mo_461726.q10, OMA.P_mo_461726.q21, OMA.P_mo_461726.q18, OMA.P_mo_461726.q20,
    fun k => ⟨OMA.P_mo_461726.q25 k, OMA.P_mo_461726.q22 k⟩⟩
