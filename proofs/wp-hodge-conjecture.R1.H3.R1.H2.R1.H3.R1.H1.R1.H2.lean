import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R1_H3_R1_H1_R1

open Filter

namespace MeshResidue

lemma clear {Z : Type} (S : Finset Z) (r : Z → ℚ) :
    ∃ (a : ℚ) (b : Z → ℤ), a ≠ 0 ∧ (∀ z ∈ S, (b z : ℚ) = a * r z) ∧
      ∀ z, r z = 0 → b z = 0 := by
  classical
  let D := ∏ z ∈ S, (r z).den
  have d : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun z _ => (r z).den_ne_zero)
  have ex : ∀ z, ∃ c : ℤ, (z ∈ S → (c : ℚ) = D * r z) ∧ (r z = 0 → c = 0) := by
    intro z
    by_cases hz : z ∈ S
    · obtain ⟨m,hm⟩ : (r z).den ∣ D := Finset.dvd_prod_of_mem (fun z => (r z).den) hz
      have eq : ((↑m * (r z).num : ℤ) : ℚ) = D * r z := by
        rw [hm, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_comm (↑(r z).den : ℚ),
          mul_assoc, Rat.den_mul_eq_num]
      refine ⟨_,fun _ => eq,fun h => ?_⟩
      apply Int.cast_injective (α := ℚ)
      rw [eq,h,mul_zero,Int.cast_zero]
    · exact ⟨0,fun h => (hz h).elim,fun _ => rfl⟩
  choose b hb using ex
  exact ⟨D,b,by exact_mod_cast d, fun z => (hb z).1,fun z => (hb z).2⟩

lemma evaluate {Z : Type} (f : (Z →₀ ℚ) →ₗ[ℚ] ℚ) (a : ℚ) (b : Z → ℤ)
    (t : Z →₀ ℚ) (hb : ∀ z ∈ t.support, (b z : ℚ) = a * f (Finsupp.single z 1)) :
    (∑ z ∈ t.support, t z * (b z : ℚ)) = a * f t := by
  have ht : (∑ z ∈ t.support, Finsupp.single z (t z)) = t := Finsupp.sum_single t
  conv => rhs; rw [← ht, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun z hz => ?_)
  have e : Finsupp.single z (t z) = t z • Finsupp.single z (1 : ℚ) := by
    rw [Finsupp.smul_single_one]
  rw [hb z hz,e,map_smul,smul_eq_mul,mul_left_comm]

lemma residue (p : ℕ) (x : ℤ) :
    ∃ r : Fin (p+1), (↑(p+1 : ℕ) : ℤ) ∣ x - r.val ∧ (x = 0 → r.val = 0) := by
  let q : ℤ := ↑(p+1 : ℕ)
  have hq : 0 < q := by unfold q; omega
  have h := Int.emod_lt_of_pos x hq
  have h' := Int.emod_nonneg x hq.ne'
  refine ⟨⟨(x % q).toNat,by unfold q at *; omega⟩,?_,by intro hx; simp [hx]⟩
  change q ∣ x - ↑(x % q).toNat
  rw [Int.toNat_of_nonneg h', Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero,
    Int.emod_emod]

end MeshResidue

open MeshResidue

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
  classical
  intro Z v E fin f hv he
  let S := v.support ∪ fin.toFinset.biUnion Finsupp.support
  obtain ⟨a,b,ha,hb,hb0⟩ := MeshResidue.clear S (fun z => f (Finsupp.single z 1))
  obtain ⟨d,c,hd,hc,_⟩ := MeshResidue.clear v.support (fun z => v z)
  let val := fun l : Z → ℤ => ∑ z ∈ v.support, c z * l z
  have eq : ∀ l, (val l : ℚ) = d * ∑ z ∈ v.support, v z * (l z : ℚ) := by
    intro l
    unfold val
    rw [Int.cast_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun z hz => by rw [Int.cast_mul,hc z hz,mul_assoc])
  have nz : val b ≠ 0 := by
    have p := eq b
    rw [evaluate f a b v (fun z hz => hb z (Finset.mem_union_left _ hz))] at p
    intro bad
    exact (mul_ne_zero hd (mul_ne_zero ha hv)) (p.symm.trans (by rw [bad,Int.cast_zero]))
  filter_upwards [eventually_ge_atTop (val b).natAbs] with p hp
  choose g hg using fun z => residue p (b z)
  refine ⟨g,?_,?_,?_⟩
  · rintro ⟨l,hl,h⟩
    have h0 : val l = 0 := by
      apply Int.cast_injective (α := ℚ)
      rw [eq,h,mul_zero,Int.cast_zero]
    have hdiv : (↑(p+1 : ℕ) : ℤ) ∣ val b - val l := by
      unfold val
      rw [← Finset.sum_sub_distrib]
      refine Finset.dvd_sum (fun z _ => ?_)
      rw [← mul_sub]
      apply dvd_mul_of_dvd_right
      simpa only [sub_sub_sub_cancel_right] using dvd_sub (hg z).1 (hl z)
    rw [h0,sub_zero] at hdiv
    have bound := Int.natAbs_le_of_dvd_ne_zero hdiv nz
    omega
  · intro t ht
    refine ⟨b,fun z => (hg z).1,?_⟩
    rw [evaluate f a b t (fun z hz => hb z (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨t,fin.mem_toFinset.mpr ht,hz⟩))),he t ht,mul_zero]
  · exact fun z hz h => hz ((hg z).2 (hb0 z h))
