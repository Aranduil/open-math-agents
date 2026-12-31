import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1

/-!
A rational consequence of possibly infinitely many rows uses only finitely
many denominators. For a given lift g we prove that M⟨v,g⟩ is a multiple
of p = n! + 1 with M fixed independently of g and n. Choose one nonzero
coordinate a/d of v. For all large n, the scalar -n! is congruent to 1
modulo p and divisible by M a. After scaling g by it, a correction at
this one coordinate yields an integral lift exactly perpendicular to v.
-/

open Filter

namespace FactorialMesh

lemma clear {Z : Type} (E : Set (Z →₀ ℚ)) (v : Z →₀ ℚ) (hv : v ∈ Submodule.span ℚ E) :
    ∃ M : ℤ, M ≠ 0 ∧ ∀ (p : ℤ) (g : Z → ℤ),
    (∀ t ∈ E, ∃ b : Z → ℤ, (∀ z, p ∣ b z - g z) ∧
      ∑ z ∈ t.support, t z * (b z : ℚ) = 0) →
    ∃ k : ℤ, (M : ℚ) * Finsupp.linearCombination ℚ (fun z => (g z : ℚ)) v = p * (k : ℚ) := by
  classical
  induction hv using Submodule.span_induction with
  | mem x hx =>
    let D := ∏ z ∈ x.support, (x z).den
    have hd : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun z _ => (x z).den_ne_zero)
    refine ⟨D,by exact_mod_cast hd,?_⟩
    intro p g h
    obtain ⟨b,hb,eq⟩ := h x hx
    have ex : ∀ z ∈ x.support, ∃ a : ℤ,
        (D : ℚ) * (x z * (g z : ℚ) - x z * (b z : ℚ)) = p * (a : ℚ) := by
      intro z hz
      obtain ⟨r,hr⟩ : (x z).den ∣ D := Finset.dvd_prod_of_mem (fun z => (x z).den) hz
      obtain ⟨s,hs⟩ := hb z
      refine ⟨-r * (x z).num * s,?_⟩
      have he : ((b z : ℚ) - g z) = p * (s : ℚ) := by exact_mod_cast hs
      rw [hr,Nat.cast_mul]
      push_cast
      linear_combination -(x z).den * (r : ℚ) * x z * he -
        (p : ℚ) * (r : ℚ) * (s : ℚ) * (x z).mul_den_eq_num
    choose! a ha using ex
    refine ⟨∑ z ∈ x.support, a z,?_⟩
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Int.cast_natCast, Int.cast_sum]
    simp only [smul_eq_mul]
    rw [← sub_zero (∑ z ∈ x.support, x z * (g z : ℚ)), ← eq, ← Finset.sum_sub_distrib,
      Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl ha
  | zero =>
    exact ⟨1,one_ne_zero,fun _ _ _ => ⟨0,by simp⟩⟩
  | add x y _ _ ih ik =>
    obtain ⟨a,ha,hx⟩ := ih
    obtain ⟨b,hb,hy⟩ := ik
    refine ⟨a*b,mul_ne_zero ha hb,?_⟩
    intro p g h
    obtain ⟨s,hs⟩ := hx p g h
    obtain ⟨t,ht⟩ := hy p g h
    refine ⟨b*s+a*t,?_⟩
    rw [map_add]
    push_cast
    linear_combination (b : ℚ) * hs + (a : ℚ) * ht
  | smul q x _ ih =>
    obtain ⟨a,ha,hx⟩ := ih
    refine ⟨a*q.den,mul_ne_zero ha (by exact_mod_cast q.den_ne_zero),?_⟩
    intro p g h
    obtain ⟨s,hs⟩ := hx p g h
    refine ⟨q.num*s,?_⟩
    rw [map_smul,smul_eq_mul]
    push_cast
    rw [← q.mul_den_eq_num]
    linear_combination q * (q.den : ℚ) * hs

end FactorialMesh

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
  classical
  intro Z v E hv
  by_cases h0 : v = 0
  · subst v
    exact Eventually.of_forall fun _ g _ => ⟨fun z => (g z).val,by simp,by simp⟩
  obtain ⟨z,hz⟩ : ∃ z, v z ≠ 0 := by
    by_contra! h
    exact h0 (Finsupp.ext h)
  obtain ⟨M,hM,clear⟩ := FactorialMesh.clear E v hv
  let A := M * (v z).num
  have ha : A ≠ 0 := mul_ne_zero hM (Rat.num_ne_zero.mpr hz)
  filter_upwards [eventually_ge_atTop A.natAbs] with n hn
  intro g zero he
  let p : ℤ := ↑(n.factorial+1 : ℕ)
  let u : Z → ℤ := fun y => (g y).val
  obtain ⟨k,hk⟩ := clear p u he
  obtain ⟨m,hm⟩ : A ∣ (n.factorial : ℤ) :=
    Int.natAbs_dvd.mp (by exact_mod_cast Nat.dvd_factorial (Int.natAbs_pos.mpr ha) hn)
  let c : ℤ := m * k * (v z).den
  let b := fun y => -(n.factorial : ℤ) * u y + p * (if y = z then c else 0)
  refine ⟨b,?_,?_⟩
  · intro y
    refine ⟨(if y = z then c else 0) - u y,?_⟩
    change b y - u y = p * _
    dsimp [b,p]
    ring
  · rw [Finsupp.linearCombination_apply, Finsupp.sum] at hk
    simp only [smul_eq_mul] at hk
    have h : (n.factorial : ℚ) = M * ((v z).num : ℚ) * m := by
      exact_mod_cast hm
    have step : ∀ y, v y * (b y : ℚ) =
        -(n.factorial : ℚ) * (v y * (u y : ℚ)) +
        (if y = z then (p : ℚ) * c * v z else 0) := by
      intro y
      by_cases e : y = z
      · subst y
        simp [b]
        ring
      · simp [b,e]
        ring
    simp_rw [step]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', if_pos
      (Finsupp.mem_support_iff.mpr hz), h]
    unfold c
    push_cast
    rw [← (v z).mul_den_eq_num]
    linear_combination -(v z) * ((v z).den : ℚ) * (m : ℚ) * hk
