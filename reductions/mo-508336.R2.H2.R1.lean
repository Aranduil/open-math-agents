import OMAReductions.R_mo_508336_R2

-- Credit: @qixingyiguan
namespace OMA.R_mo_508336_R2_H2_R1

open SimpleGraph Finset OMA.S_mo_508336

private def bit (v : ℝ) := v = 0 ∨ v = 1

/-- Encode upper and lower incidences at each middle vertex.
The four displayed entries form a square through two distinct offsets. -/
def H1 : Prop :=
  ∀ (N : ℕ) [NeZero N] (A : Finset (ZMod N)) (G : SimpleGraph (Fin 3 × ZMod N)),
    G ≤ cyclicGraph A → (cycleGraph 4).Free G →
    ∃ u l : ZMod N → ↥A → ℝ,
      (∀ x a, bit (u x a) ∧ bit (l x a)) ∧
      (G.edgeSet.ncard : ℝ) = ∑ x, ∑ a, (u x a + l x a) ∧
      ∀ x y (a b : ↥A), a ≠ b → y = x + a.val - b.val →
        u x a + l x b + u y b + l y a ≤ 3

/-- A Boolean-lattice incidence bound, independent of any cyclic group.
The two middle vertices S+b and S+a cannot both mark both directions. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ m : ℕ, 0 < m ∧
    ∀ (I : Type) [Fintype I] [DecidableEq I], m ≤ Fintype.card I →
    ∀ w : Finset I → I → ℝ, (∀ S a, bit (w S a)) →
    (∀ (S : Finset I) (a b : I), a ∉ S → b ∉ S → a ≠ b →
      w (insert b S) a + w (insert b S) b + w (insert a S) b + w (insert a S) a ≤ 3) →
    2 * (∑ S, ∑ a, w S a) ≤ (1+δ) * Fintype.card I * Fintype.card (Finset I)

private theorem translate {N : ℕ} [NeZero N] (t : ZMod N) (f : ZMod N → ℝ) :
    (∑ z, f (z+t)) = ∑ z, f z :=
  Fintype.sum_equiv (Equiv.addRight t) _ _ (fun _ => rfl)

theorem main : H1 → H2 → OMA.R_mo_508336_R2.H2 := by
  classical
  intro encode lattice δ hδ
  obtain ⟨m,hm,upper⟩ := lattice δ hδ
  refine ⟨m,hm,?_⟩
  intro n N hn hN A hA G sub free _
  letI : NeZero N := ⟨by omega⟩
  obtain ⟨u,l,binary,edges,sq⟩ := encode N A G sub free
  have size : Fintype.card ↥A = n := (Fintype.card_coe A).trans hA
  let v (S : Finset ↥A) := ∑ a ∈ S, a.val
  let P (z : ZMod N) (S : Finset ↥A) (a : ↥A) :=
    if a ∈ S then l (z + v S) a else u (z + v S) a
  let M (z : ZMod N) (S : Finset ↥A) (a : ↥A) :=
    if a ∈ S then u (z + -v S) a else l (z + -v S) a
  have lim := upper ↥A (by omega)
  let B : ℝ := (1+δ) * Fintype.card ↥A * Fintype.card (Finset ↥A)
  have pos (z : ZMod N) : 2 * (∑ S, ∑ a, P z S a) ≤ B := by
    apply lim
    · intro S a
      unfold P
      split
      · exact (binary _ _).2
      · exact (binary _ _).1
    intro S a b ha hb ne
    simp [P,ha,hb,ne,ne.symm]
    apply sq _ _ a b ne
    simp only [v, sum_insert ha, sum_insert hb]
    abel
  have neg (z : ZMod N) : 2 * (∑ S, ∑ a, M z S a) ≤ B := by
    apply lim
    · intro S a
      unfold M
      split
      · exact (binary _ _).1
      · exact (binary _ _).2
    intro S a b ha hb ne
    have h := sq (z + -v (insert b S)) (z + -v (insert a S)) b a ne.symm (by
      simp only [v, sum_insert ha, sum_insert hb]
      abel)
    simp [M,ha,hb,ne,ne.symm]
    linarith only [h]
  have both (S : Finset ↥A) (a : ↥A) :
      (∑ z, (P z S a + M z S a)) = ∑ z, (u z a + l z a) := by
    rw [sum_add_distrib, sum_add_distrib]
    by_cases ha : a ∈ S
    · simp only [P,M,if_pos ha]
      rw [translate (v S) (fun x => l x a), translate (-v S) (fun x => u x a), add_comm]
    · simp only [P,M,if_neg ha]
      rw [translate (v S) (fun x => u x a), translate (-v S) (fun x => l x a)]
  have total (S : Finset ↥A) :
      (∑ z, ∑ a, (P z S a + M z S a)) = (G.edgeSet.ncard : ℝ) := by
    rw [sum_comm]
    simp_rw [both]
    rw [sum_comm, edges]
  have bound : (∑ z, ∑ S, ∑ a, (P z S a + M z S a)) ≤ ∑ _z : ZMod N, B := by
    refine sum_le_sum fun z _ => ?_
    simp only [sum_add_distrib]
    linarith only [pos z, neg z]
  rw [sum_comm] at bound
  simp only [total, sum_const, card_univ, nsmul_eq_mul, ZMod.card] at bound
  have hc : 0 < (Fintype.card (Finset ↥A) : ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hc
  refine bound.trans_eq ?_
  unfold B
  rw [size]
  ring

end OMA.R_mo_508336_R2_H2_R1
