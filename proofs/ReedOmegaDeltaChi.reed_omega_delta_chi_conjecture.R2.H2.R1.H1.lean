import OMAReductions.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2_H2_R1
import Mathlib

/-!
# Maximal independent set deletion at a minimal Reed counterexample

Step `ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture.R2.H2.R1.H1`. Credit: @ordinarybob.
-/

namespace OMA.P_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2_H2_R1_H1

open SimpleGraph Finset OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2_H2_R1
open scoped Classical ENat

private lemma exists_maximal_isIndepSet {V : Type} [Finite V] (G : SimpleGraph V) :
    ∃ S : Set V, Maximal G.IsIndepSet S := by
  let _ := Fintype.ofFinite V
  let F : Finset (Finset V) :=
    (Finset.univ : Finset V).powerset.filter (fun s => G.IsIndepSet (s : Set V))
  have hFne : F.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    intro x hx
    simp at hx
  obtain ⟨s, hsF, hsmax⟩ := Finset.exists_max_image F Finset.card hFne
  have hs_ind : G.IsIndepSet (s : Set V) := (Finset.mem_filter.mp hsF).2
  refine ⟨(s : Set V), hs_ind, ?_⟩
  intro T hT hsub
  have htF : T.toFinset ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), by simpa using hT⟩
  have hst : s ⊆ T.toFinset := fun x hx => Set.mem_toFinset.mpr (hsub hx)
  have hcard : T.toFinset.card ≤ s.card := hsmax T.toFinset htF
  have heq : s = T.toFinset := Finset.eq_of_subset_of_card_le hst hcard
  intro x hx
  have : x ∈ T.toFinset := Set.mem_toFinset.mpr hx
  rw [← heq] at this
  exact this

private lemma maximal_isIndepSet_props {V : Type} [Finite V] [Nonempty V] (G : SimpleGraph V)
    {w d k : ℕ} (hw : G.ecliqueNum = w) (hd : G.emaxDegree = d) (hd0 : 0 < d)
    (hle : w + d + 1 ≤ 2 * k) (hnotcol : ¬ G.Colorable k)
    (hsub : ∀ T : Set V, (∃ v, v ∉ T) →
      2 * (G.induce T).chromaticNumber ≤ (G.induce T).ecliqueNum + (G.induce T).emaxDegree + 2)
    {S : Set V} (hS : Maximal G.IsIndepSet S) :
    w + d + 1 = 2 * k ∧ (G.induce Sᶜ).ecliqueNum = w ∧
      (G.induce Sᶜ).emaxDegree + 1 = d ∧ (G.induce Sᶜ).chromaticNumber = k := by
  have hSne : ∃ v : V, v ∉ Sᶜ := by
    by_contra hemp
    push Not at hemp
    obtain ⟨v0⟩ := ‹Nonempty V›
    have hsing : G.IsIndepSet ({v0} : Set V) := by
      intro x hx y hy hxy
      simp only [Set.mem_singleton_iff] at hx hy
      exact (hxy (hx.trans hy.symm)).elim
    have hsubS : S ⊆ ({v0} : Set V) := fun x hx => absurd hx (hemp x)
    have hv0S : v0 ∈ S := hS.2 hsing hsubS (Set.mem_singleton v0)
    exact hemp v0 hv0S
  have hclq : (G.induce Sᶜ).ecliqueNum ≤ (w : ℕ∞) := hw ▸ subClique G Sᶜ
  have hdeg : (G.induce Sᶜ).emaxDegree ≤ ((d - 1 : ℕ) : ℕ∞) := by
    refine iSup_le fun x => ?_
    have hex_adj : ∃ s ∈ S, G.Adj x.val s := by
      by_contra hno
      push Not at hno
      have hind : G.IsIndepSet (insert x.val S) := by
        intro a ha b hb hab
        rcases Set.mem_insert_iff.mp ha with rfl | haS
        · rcases Set.mem_insert_iff.mp hb with rfl | hbS
          · exact (hab rfl).elim
          · exact hno b hbS
        · rcases Set.mem_insert_iff.mp hb with rfl | hbS
          · exact fun hadj => hno a haS hadj.symm
          · exact hS.1 haS hbS hab
      have hxS : x.val ∈ S := hS.2 hind (Set.subset_insert _ _) (Set.mem_insert _ _)
      exact x.property hxS
    obtain ⟨s, hsS, hxs⟩ := hex_adj
    have himg : Subtype.val '' (G.induce Sᶜ).neighborSet x ⊆ G.neighborSet x.val := by
      rintro y ⟨z, hz, rfl⟩
      exact hz
    have hs_not : s ∉ Subtype.val '' (G.induce Sᶜ).neighborSet x := by
      rintro ⟨z, _, rfl⟩
      exact z.property hsS
    have hins : insert s (Subtype.val '' (G.induce Sᶜ).neighborSet x) ⊆ G.neighborSet x.val :=
      Set.insert_subset hxs himg
    have h1 : (G.induce Sᶜ).edegree x + 1 ≤ (d : ℕ∞) := by
      calc (G.induce Sᶜ).edegree x + 1
          = (Subtype.val '' (G.induce Sᶜ).neighborSet x).encard + 1 := by
              unfold SimpleGraph.edegree
              rw [Subtype.val_injective.encard_image]
        _ = (insert s (Subtype.val '' (G.induce Sᶜ).neighborSet x)).encard := by
              rw [Set.encard_insert_of_notMem hs_not]
        _ ≤ (G.neighborSet x.val).encard := Set.encard_le_encard hins
        _ = G.edegree x.val := rfl
        _ ≤ G.emaxDegree := le_iSup G.edegree x.val
        _ = (d : ℕ∞) := hd
    cases hm : (G.induce Sᶜ).edegree x with
    | top => rw [hm] at h1; simp at h1
    | coe m =>
      rw [hm] at h1
      have hm' : m + 1 ≤ d := by exact_mod_cast h1
      exact_mod_cast (show m ≤ d - 1 by omega)
  have hkpos : 0 < k := by omega
  have hchi : (k : ℕ∞) ≤ (G.induce Sᶜ).chromaticNumber := by
    by_contra hlt
    have hle_km1 : (G.induce Sᶜ).chromaticNumber ≤ ((k - 1 : ℕ) : ℕ∞) := by
      have hlt' : (G.induce Sᶜ).chromaticNumber < (k : ℕ∞) := lt_of_not_ge hlt
      cases hm : (G.induce Sᶜ).chromaticNumber with
      | top => rw [hm] at hlt'; simp at hlt'
      | coe m =>
        rw [hm] at hlt'
        have hm' : m < k := by exact_mod_cast hlt'
        exact_mod_cast (show m ≤ k - 1 by omega)
    obtain ⟨C⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp hle_km1
    refine hnotcol ⟨SimpleGraph.Coloring.mk (fun v =>
      if hv : v ∈ S then ⟨k - 1, by omega⟩ else ⟨(C ⟨v, hv⟩).val, by omega⟩) ?_⟩
    intro a b hab
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · exact (hS.1 ha hb (G.ne_of_adj hab) hab).elim
    · simp only [dif_pos ha, dif_neg hb]
      intro heq
      have hval := congrArg Fin.val heq
      dsimp only at hval
      have := (C ⟨b, hb⟩).isLt
      omega
    · simp only [dif_neg ha, dif_pos hb]
      intro heq
      have hval := congrArg Fin.val heq
      dsimp only at hval
      have := (C ⟨a, ha⟩).isLt
      omega
    · simp only [dif_neg ha, dif_neg hb]
      intro heq
      have hval := congrArg Fin.val heq
      dsimp only at hval
      exact C.valid (v := ⟨a, ha⟩) (w := ⟨b, hb⟩) hab (Fin.ext hval)
  have hbound := hsub Sᶜ hSne
  cases hc : (G.induce Sᶜ).ecliqueNum with
  | top => rw [hc] at hclq; simp at hclq
  | coe c =>
    cases he : (G.induce Sᶜ).emaxDegree with
    | top => rw [he] at hdeg; simp at hdeg
    | coe e =>
      cases hq : (G.induce Sᶜ).chromaticNumber with
      | top =>
        rw [hq, hc, he] at hbound
        have htop : (2 : ℕ∞) * ⊤ = ⊤ := ENat.mul_top (by decide)
        rw [htop] at hbound
        have hfin : ((c : ℕ∞) + (e : ℕ∞) + 2) ≠ ⊤ := by
          exact_mod_cast ENat.natCast_ne_top (c + e + 2)
        exact (hfin (top_le_iff.mp hbound)).elim
      | coe q =>
        rw [hc] at hclq
        rw [he] at hdeg
        rw [hq] at hchi
        rw [hq, hc, he] at hbound
        have hc' : c ≤ w := by exact_mod_cast hclq
        have he' : e ≤ d - 1 := by exact_mod_cast hdeg
        have hq' : k ≤ q := by exact_mod_cast hchi
        have hb' : 2 * q ≤ c + e + 2 := by exact_mod_cast hbound
        refine ⟨by omega, ?_, ?_, ?_⟩
        · exact_mod_cast (show c = w by omega)
        · exact_mod_cast (show e + 1 = d by omega)
        · exact_mod_cast (show q = k by omega)

end OMA.P_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2_H2_R1_H1

open OMA.P_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2_H2_R1_H1

theorem OMA.solution :
    OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2_H2_R1.H1 := by
  intro V _ _ G w d k hw hd hd0 hle hnotcol hsub
  obtain ⟨S0, hS0⟩ := exists_maximal_isIndepSet G
  refine ⟨(maximal_isIndepSet_props G hw hd hd0 hle hnotcol hsub hS0).1, ?_⟩
  intro S hS
  exact (maximal_isIndepSet_props G hw hd hd0 hle hnotcol hsub hS).2
