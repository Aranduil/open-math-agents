import OMAReductions.R_molecular_graph_global_rigidity_conjecture_R2_H2_R1
import Mathlib

-- Credit: @GusEllerm

namespace OMA.P_molecular_graph_global_rigidity_conjecture_R2_H2_R1_H1

open Finset OMA.S_molecular_graph_global_rigidity_conjecture

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private def dot3 (a b : E3) : ℝ :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2

private def cross3 (a b : E3) : E3 :=
  WithLp.toLp 2 fun
    | ⟨0, _⟩ => a 1 * b 2 - a 2 * b 1
    | ⟨1, _⟩ => a 2 * b 0 - a 0 * b 2
    | ⟨2, _⟩ => a 0 * b 1 - a 1 * b 0

private lemma dot3_add_smul (v u : E3) (c : ℝ) :
    dot3 (v + c • u) (v + c • u) = dot3 v v + 2 * c * dot3 v u + c ^ 2 * dot3 u u := by
  simp only [dot3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma dist_sq_eq_dot3 (a b : E3) :
    dist a b ^ 2 = dot3 (a - b) (a - b) := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  rw [Fin.sum_univ_three]
  simp only [dot3, PiLp.sub_apply, Real.dist_eq, sq_abs]
  ring

private lemma exists_algIndep_fin : ∀ m : ℕ, ∃ f : Fin m → ℝ, AlgebraicIndependent ℚ f
  | 0 => by
    refine ⟨Fin.elim0, ?_⟩
    rw [algebraicIndependent_iff]
    intro P hP
    have hconst : P = MvPolynomial.C (P.coeff 0) := by
      ext d
      have hd : d = 0 := Subsingleton.elim d 0
      subst hd
      simp
    rw [hconst, MvPolynomial.aeval_C] at hP
    have hc : P.coeff 0 = 0 := (algebraMap ℚ ℝ).injective (by simpa using hP)
    rw [hconst, hc, map_zero]
  | m + 1 => by
    obtain ⟨f, hf⟩ := exists_algIndep_fin m
    let bad : Set ℝ :=
      {r : ℝ | ∃ P : MvPolynomial (Fin (m + 1)) ℚ,
        P ≠ 0 ∧ MvPolynomial.aeval (Fin.snoc f r) P = 0}
    have hbad_count : bad.Countable := by
      have hunion : bad =
          ⋃ P : {P : MvPolynomial (Fin (m + 1)) ℚ // P ≠ 0},
            {r : ℝ | MvPolynomial.aeval (Fin.snoc f r) P.1 = 0} := by
        ext r
        simp [bad]
      rw [hunion]
      have : Countable (MvPolynomial (Fin (m + 1)) ℚ) :=
        Function.Injective.countable
          (f := fun P : MvPolynomial (Fin (m + 1)) ℚ =>
            (Finsupp.onFinset P.support (fun s => P.coeff s)
              (fun s hs => MvPolynomial.mem_support_iff.mpr hs) :
                (Fin (m + 1) →₀ ℕ) →₀ ℚ))
          (fun P Q h => by
            ext s
            exact DFunLike.congr_fun h s)
      apply Set.countable_iUnion
      rintro ⟨P, hP⟩
      let evalX : Fin (m + 1) → Polynomial ℝ :=
        Fin.snoc (fun i : Fin m => Polynomial.C (f i)) Polynomial.X
      let Q : Polynomial ℝ :=
        MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap ℚ ℝ)) evalX P
      have hQ_eval : ∀ r : ℝ, Q.eval r = MvPolynomial.aeval (Fin.snoc f r) P := by
        intro r
        have hcomp :
            (Polynomial.evalRingHom r).comp
                (MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap ℚ ℝ)) evalX) =
              (MvPolynomial.aeval (Fin.snoc f r)).toRingHom := by
          apply MvPolynomial.ringHom_ext
          · intro q
            simp
          · intro k
            refine Fin.lastCases ?_ ?_ k
            · simp [evalX]
            · intro i
              simp [evalX]
        exact RingHom.congr_fun hcomp P
      have hQ_ne : Q ≠ 0 := by
        obtain ⟨s₀, hs₀⟩ : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
        let d : ℕ := s₀ (Fin.last m)
        let proj (s : Fin (m + 1) →₀ ℕ) : Fin m →₀ ℕ :=
          Finsupp.onFinset univ (fun i => s i.castSucc) (fun i _ => mem_univ i)
        let Pd : MvPolynomial (Fin m) ℚ :=
          ∑ s ∈ P.support.filter (fun s => s (Fin.last m) = d),
            MvPolynomial.monomial (proj s) (P.coeff s)
        have hproj_inj : ∀ s₁ s₂ : Fin (m + 1) →₀ ℕ,
            s₁ (Fin.last m) = d → s₂ (Fin.last m) = d → proj s₁ = proj s₂ → s₁ = s₂ := by
          intro s₁ s₂ h1 h2 hproj
          ext k
          refine Fin.lastCases ?_ ?_ k
          · rw [h1, h2]
          · intro i
            exact DFunLike.congr_fun hproj i
        have hPd_ne : Pd ≠ 0 := by
          intro hzero
          have hcoeff : Pd.coeff (proj s₀) = 0 := by rw [hzero, MvPolynomial.coeff_zero]
          have hcalc : Pd.coeff (proj s₀) = P.coeff s₀ := by
            dsimp only [Pd]
            rw [MvPolynomial.coeff_sum]
            rw [sum_eq_single s₀]
            · simp [MvPolynomial.coeff_monomial]
            · intro s hs hne
              have hsd : s (Fin.last m) = d := (mem_filter.mp hs).2
              rw [MvPolynomial.coeff_monomial, if_neg]
              intro hpeq
              exact hne (hproj_inj s s₀ hsd rfl hpeq)
            · intro hnot
              exfalso
              exact hnot (mem_filter.mpr ⟨hs₀, rfl⟩)
          rw [hcalc] at hcoeff
          exact (MvPolynomial.mem_support_iff.mp hs₀) hcoeff
        have hQ_coeff : Q.coeff d = MvPolynomial.aeval f Pd := by
          have hQ_expand : Q =
              ∑ s ∈ P.support,
                Polynomial.C (algebraMap ℚ ℝ (P.coeff s) * ∏ i : Fin m, f i ^ s i.castSucc) *
                  Polynomial.X ^ s (Fin.last m) := by
            dsimp only [Q]
            conv_lhs => rw [MvPolynomial.as_sum P]
            simp only [map_sum, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial,
              RingHom.comp_apply, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
            apply sum_congr rfl
            intro s _
            rw [Fin.prod_univ_castSucc]
            simp only [evalX, Fin.snoc_castSucc, Fin.snoc_last, ← map_pow, ← map_prod]
            rw [← mul_assoc, ← map_mul]
          rw [hQ_expand, Polynomial.finsetSum_coeff]
          have hterm : ∀ s ∈ P.support,
              (Polynomial.C (algebraMap ℚ ℝ (P.coeff s) * ∏ i : Fin m, f i ^ s i.castSucc) *
                Polynomial.X ^ s (Fin.last m)).coeff d =
              if s (Fin.last m) = d then
                algebraMap ℚ ℝ (P.coeff s) * ∏ i : Fin m, f i ^ s i.castSucc
              else 0 := by
            intro s _
            rw [Polynomial.coeff_C_mul_X_pow]
            by_cases hsd : s (Fin.last m) = d
            · rw [if_pos hsd.symm, if_pos hsd]
            · rw [if_neg (Ne.symm hsd), if_neg hsd]
          rw [sum_congr rfl hterm, ← sum_filter]
          dsimp only [Pd]
          rw [map_sum]
          apply sum_congr rfl
          intro s _
          rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
          simp [proj]
        intro hQ0
        have hcd0 : MvPolynomial.aeval f Pd = 0 := by
          rw [← hQ_coeff, hQ0, Polynomial.coeff_zero]
        exact hPd_ne ((algebraicIndependent_iff.mp hf) Pd hcd0)
      have hfin : {r : ℝ | Q.eval r = 0}.Finite := by
        refine (Q.roots.toFinset.finite_toSet).subset ?_
        intro r hr
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne]
        exact hr
      exact (by simpa [hQ_eval] using hfin : {r : ℝ | MvPolynomial.aeval (Fin.snoc f r) P = 0}.Finite).countable
    have hex : ∃ r : ℝ, r ∉ bad := by
      by_contra h
      push Not at h
      have huniv : (Set.univ : Set ℝ) ⊆ bad := fun r _ => h r
      have hcount_real : (Set.univ : Set ℝ).Countable := hbad_count.mono huniv
      exact Cardinal.not_countable_real hcount_real
    obtain ⟨r, hr⟩ := hex
    refine ⟨Fin.snoc f r, ?_⟩
    rw [algebraicIndependent_iff]
    intro P hP
    by_contra hne
    exact hr ⟨P, hne, hP⟩

private lemma exists_generic (n : ℕ) : ∃ p : Fin n → E3, IsGeneric p := by
  obtain ⟨g, hg⟩ := exists_algIndep_fin (n * 3)
  let p : Fin n → E3 := fun i => WithLp.toLp 2 (fun j => g (finProdFinEquiv (i, j)))
  refine ⟨p, ?_⟩
  change AlgebraicIndependent ℚ (fun c : Fin n × Fin 3 => g (finProdFinEquiv c))
  rw [algebraicIndependent_iff]
  intro P hP
  have hQ : MvPolynomial.aeval g (MvPolynomial.rename finProdFinEquiv P) = 0 := by
    rw [MvPolynomial.aeval_rename]
    exact hP
  have hren : MvPolynomial.rename finProdFinEquiv P = 0 :=
    (algebraicIndependent_iff.mp hg) _ hQ
  exact (MvPolynomial.rename_injective finProdFinEquiv finProdFinEquiv.injective)
    (by rw [hren, map_zero])

private lemma generic_noncoplanar {n : ℕ} (p : Fin n → E3) (hp : IsGeneric p)
    (s₀ s₁ s₂ w : Fin n)
    (h01 : s₀ ≠ s₁) (h02 : s₀ ≠ s₂) (h12 : s₁ ≠ s₂)
    (hw0 : w ≠ s₀) (hw1 : w ≠ s₁) (hw2 : w ≠ s₂) :
    dot3 (p w - p s₀) (cross3 (p s₁ - p s₀) (p s₂ - p s₀)) ≠ 0 := by
  let Xv (v : Fin n) (k : Fin 3) : MvPolynomial (Fin n × Fin 3) ℚ := MvPolynomial.X (v, k)
  let dx (k : Fin 3) := Xv w k - Xv s₀ k
  let dy (k : Fin 3) := Xv s₁ k - Xv s₀ k
  let dz (k : Fin 3) := Xv s₂ k - Xv s₀ k
  let P : MvPolynomial (Fin n × Fin 3) ℚ :=
    dx 0 * (dy 1 * dz 2 - dy 2 * dz 1) +
      dx 1 * (dy 2 * dz 0 - dy 0 * dz 2) +
      dx 2 * (dy 0 * dz 1 - dy 1 * dz 0)
  have hP_ne : P ≠ 0 := by
    let val : Fin n × Fin 3 → ℚ := fun c =>
      if c = (w, 0) ∨ c = (s₁, 1) ∨ c = (s₂, 2) then 1 else 0
    have heval : MvPolynomial.eval val P = 1 := by
      simp only [P, dx, dy, dz, Xv, map_add, map_sub, map_mul, MvPolynomial.eval_X, val]
      simp [h01, h02, h12, hw1, hw2, h12.symm, hw0.symm, hw1.symm, hw2.symm]
    intro h0
    rw [h0, map_zero] at heval
    norm_num at heval
  have haeval :
      MvPolynomial.aeval (fun c : Fin n × Fin 3 => p c.1 c.2) P =
        dot3 (p w - p s₀) (cross3 (p s₁ - p s₀) (p s₂ - p s₀)) := by
    simp only [P, dx, dy, dz, Xv, map_add, map_sub, map_mul, MvPolynomial.aeval_X,
      dot3, cross3, PiLp.sub_apply]
  intro hzero
  rw [← haeval] at hzero
  exact hP_ne ((algebraicIndependent_iff.mp hp) P hzero)

private lemma pad_to_three {n : ℕ} (S U : Finset (Fin n)) (hSU : S ⊆ U)
    (hS : S.card ≤ 3) (hU : 3 ≤ U.card) :
    ∃ T : Finset (Fin n), S ⊆ T ∧ T ⊆ U ∧ T.card = 3 := by
  have haux : ∀ k : ℕ, ∀ A : Finset (Fin n), A ⊆ U → A.card + k = 3 →
      ∃ T : Finset (Fin n), A ⊆ T ∧ T ⊆ U ∧ T.card = 3 := by
    intro k
    induction k with
    | zero =>
      intro A hAU hA
      exact ⟨A, Subset.rfl, hAU, by omega⟩
    | succ k ih =>
      intro A hAU hA
      have hne : (U \ A).Nonempty := by
        rw [← card_pos, card_sdiff_of_subset hAU]
        omega
      obtain ⟨v, hv⟩ := hne
      have hvU : v ∈ U := (mem_sdiff.mp hv).1
      have hvA : v ∉ A := (mem_sdiff.mp hv).2
      have hsub : insert v A ⊆ U := insert_subset hvU hAU
      have hcard : (insert v A).card + k = 3 := by
        rw [card_insert_of_notMem hvA]; omega
      obtain ⟨T, hAT, hTU, hT3⟩ := ih (insert v A) hsub hcard
      exact ⟨T, Subset.trans (subset_insert v A) hAT, hTU, hT3⟩
  exact haux (3 - S.card) S hSU (by omega)

private lemma four_connected_of_globally_rigid {n : ℕ} (hn : 5 ≤ n)
    (G : SimpleGraph (Fin n)) (hrigid : IsGloballyRigid G) : IsFourConnected G := by
  refine ⟨hn, ?_⟩
  intro S hS
  classical
  let Sc : Set (Fin n) := (S : Set (Fin n))ᶜ
  let H := G.induce Sc
  by_contra hnc
  have hSc_card : 2 ≤ (univ \ S).card := by
    rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin]
    omega
  have hne_Sc : Nonempty Sc := by
    have hpos : (univ \ S).Nonempty := card_pos.mp (by omega)
    obtain ⟨v, hv⟩ := hpos
    exact ⟨⟨v, by simpa [Sc] using (mem_sdiff.mp hv).2⟩⟩
  have hnp : ¬ H.Preconnected := fun hp => hnc ⟨hp⟩
  unfold SimpleGraph.Preconnected at hnp
  push Not at hnp
  obtain ⟨x, y, hxy⟩ := hnp
  let a₀ : Fin n := x.1
  let b₀ : Fin n := y.1
  have ha₀S : a₀ ∉ S := x.2
  have hb₀S : b₀ ∉ S := y.2
  have hab : a₀ ≠ b₀ := by
    intro h
    have hxy_eq : x = y := Subtype.ext h
    subst hxy_eq
    exact hxy (SimpleGraph.Reachable.refl x)
  let U : Finset (Fin n) := (univ.erase a₀).erase b₀
  have hSU : S ⊆ U := by
    intro v hv
    refine mem_erase.mpr ⟨fun h => hb₀S (h ▸ hv), mem_erase.mpr ⟨fun h => ha₀S (h ▸ hv), mem_univ v⟩⟩
  have hU_card : 3 ≤ U.card := by
    have hb_mem : b₀ ∈ univ.erase a₀ := mem_erase.mpr ⟨hab.symm, mem_univ b₀⟩
    rw [card_erase_of_mem hb_mem, card_erase_of_mem (mem_univ a₀), card_univ, Fintype.card_fin]
    omega
  obtain ⟨T, hST, hTU, hT3⟩ := pad_to_three S U hSU hS hU_card
  obtain ⟨s₀, s₁, s₂, h01, h02, h12, hTeq⟩ := card_eq_three.mp hT3
  have hs_ne : ∀ s ∈ T, s ≠ a₀ ∧ s ≠ b₀ := by
    intro s hs
    have hsU := hTU hs
    exact ⟨(mem_erase.mp (mem_erase.mp hsU).2).1, (mem_erase.mp hsU).1⟩
  have hs0_ne := hs_ne s₀ (by rw [hTeq]; simp)
  have hs1_ne := hs_ne s₁ (by rw [hTeq]; simp)
  have hs2_ne := hs_ne s₂ (by rw [hTeq]; simp)
  obtain ⟨p, hp⟩ := exists_generic n
  let x₀ : E3 := p s₀
  let u : E3 := cross3 (p s₁ - x₀) (p s₂ - x₀)
  have ha₀_dot : dot3 (p a₀ - x₀) u ≠ 0 :=
    generic_noncoplanar p hp s₀ s₁ s₂ a₀ h01 h02 h12
      hs0_ne.1.symm hs1_ne.1.symm hs2_ne.1.symm
  have hb₀_dot : dot3 (p b₀ - x₀) u ≠ 0 :=
    generic_noncoplanar p hp s₀ s₁ s₂ b₀ h01 h02 h12
      hs0_ne.2.symm hs1_ne.2.symm hs2_ne.2.symm
  have hu_pos : 0 < dot3 u u := by
    have hnn : 0 ≤ dot3 u u := by
      dsimp only [dot3]
      nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
    rcases lt_or_eq_of_le hnn with hlt | heq
    · exact hlt
    · exfalso
      have h0 : u 0 = 0 := by dsimp only [dot3] at heq; nlinarith
      have h1 : u 1 = 0 := by dsimp only [dot3] at heq; nlinarith
      have h2 : u 2 = 0 := by dsimp only [dot3] at heq; nlinarith
      apply ha₀_dot
      simp [dot3, h0, h1, h2]
  have hs_orth : ∀ s ∈ S, dot3 (p s - x₀) u = 0 := by
    intro s hs
    have hsT : s ∈ T := hST hs
    rw [hTeq, mem_insert, mem_insert, mem_singleton] at hsT
    rcases hsT with rfl | rfl | rfl
    · simp [dot3, x₀]
    · simp only [dot3, u, cross3, PiLp.sub_apply]
      ring
    · simp only [dot3, u, cross3, PiLp.sub_apply]
      ring
  let R (z : E3) : E3 := z - (2 * dot3 (z - x₀) u / dot3 u u) • u
  have hR_fix : ∀ s ∈ S, R (p s) = p s := by
    intro s hs
    simp [R, hs_orth s hs]
  have hR_dist : ∀ z w : E3, dist (R z) (R w) = dist z w := by
    intro z w
    have hsq : dist (R z) (R w) ^ 2 = dist z w ^ 2 := by
      rw [dist_sq_eq_dot3, dist_sq_eq_dot3]
      have hlin : dot3 (z - x₀) u - dot3 (w - x₀) u = dot3 (z - w) u := by
        simp only [dot3, PiLp.sub_apply]; ring
      have hvec : R z - R w = (z - w) + (-(2 * dot3 (z - w) u / dot3 u u)) • u := by
        ext i
        simp only [R, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hne : dot3 u u ≠ 0 := hu_pos.ne'
        rw [← hlin]
        field_simp [hne]
        ring
      rw [hvec, dot3_add_smul]
      have hne : dot3 u u ≠ 0 := hu_pos.ne'
      field_simp [hne]
      ring
    nlinarith [dist_nonneg (x := R z) (y := R w), dist_nonneg (x := z) (y := w)]
  let inB (v : Fin n) : Prop := ∃ hv : v ∈ Sc, ¬ H.Reachable x ⟨v, hv⟩
  let q (v : Fin n) : E3 := if inB v then R (p v) else p v
  have hq_adj : ∀ v w : Fin n, G.Adj v w → dist (q v) (q w) = dist (p v) (p w) := by
    intro v w hadj
    by_cases hv : inB v <;> by_cases hw : inB w
    · simp only [q, if_pos hv, if_pos hw]
      exact hR_dist (p v) (p w)
    · have hwS : w ∈ S := by
        by_contra hw_not
        have hw_mem : w ∈ Sc := hw_not
        have hreach_w : H.Reachable x ⟨w, hw_mem⟩ := by
          by_contra hnr
          exact hw ⟨hw_mem, hnr⟩
        obtain ⟨hv_mem, hnr_v⟩ := hv
        have hadjH : H.Adj ⟨w, hw_mem⟩ ⟨v, hv_mem⟩ := hadj.symm
        exact hnr_v (hreach_w.trans hadjH.reachable)
      dsimp only [q]
      rw [if_pos hv, if_neg hw]
      calc
        dist (R (p v)) (p w) = dist (R (p v)) (R (p w)) := by rw [hR_fix w hwS]
        _ = dist (p v) (p w) := hR_dist (p v) (p w)
    · have hvS : v ∈ S := by
        by_contra hv_not
        have hv_mem : v ∈ Sc := hv_not
        have hreach_v : H.Reachable x ⟨v, hv_mem⟩ := by
          by_contra hnr
          exact hv ⟨hv_mem, hnr⟩
        obtain ⟨hw_mem, hnr_w⟩ := hw
        have hadjH : H.Adj ⟨v, hv_mem⟩ ⟨w, hw_mem⟩ := hadj
        exact hnr_w (hreach_v.trans hadjH.reachable)
      dsimp only [q]
      rw [if_neg hv, if_pos hw]
      calc
        dist (p v) (R (p w)) = dist (R (p v)) (R (p w)) := by rw [hR_fix v hvS]
        _ = dist (p v) (p w) := hR_dist (p v) (p w)
    · simp only [q, if_neg hv, if_neg hw]
  have hsame : dist (q a₀) (q b₀) = dist (p a₀) (p b₀) := hrigid p q hp hq_adj a₀ b₀
  have hqa : q a₀ = p a₀ := by
    have hna : ¬ inB a₀ := by
      rintro ⟨ha_mem, hnr⟩
      exact hnr (SimpleGraph.Reachable.refl x)
    simp [q, hna]
  have hqb : q b₀ = R (p b₀) := by
    have hnb : inB b₀ := ⟨y.2, hxy⟩
    simp [q, hnb]
  rw [hqa, hqb] at hsame
  have hsq_eq : dist (p a₀) (R (p b₀)) ^ 2 = dist (p a₀) (p b₀) ^ 2 := by
    rw [hsame]
  rw [dist_sq_eq_dot3, dist_sq_eq_dot3] at hsq_eq
  have hdiff :
      dot3 (p a₀ - R (p b₀)) (p a₀ - R (p b₀)) - dot3 (p a₀ - p b₀) (p a₀ - p b₀) =
        4 * dot3 (p a₀ - x₀) u * dot3 (p b₀ - x₀) u / dot3 u u := by
    have hvec : p a₀ - R (p b₀) =
        (p a₀ - p b₀) + (2 * dot3 (p b₀ - x₀) u / dot3 u u) • u := by
      ext i
      simp only [R, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hlin : dot3 (p a₀ - p b₀) u = dot3 (p a₀ - x₀) u - dot3 (p b₀ - x₀) u := by
      simp only [dot3, PiLp.sub_apply]; ring
    rw [hvec, dot3_add_smul, hlin]
    have hne : dot3 u u ≠ 0 := hu_pos.ne'
    field_simp [hne]
    ring
  have hzero : 4 * dot3 (p a₀ - x₀) u * dot3 (p b₀ - x₀) u / dot3 u u = 0 := by
    linarith
  have hne_rhs : 4 * dot3 (p a₀ - x₀) u * dot3 (p b₀ - x₀) u / dot3 u u ≠ 0 := by
    refine div_ne_zero ?_ hu_pos.ne'
    exact mul_ne_zero (mul_ne_zero (by norm_num) ha₀_dot) hb₀_dot
  exact hne_rhs hzero

end OMA.P_molecular_graph_global_rigidity_conjecture_R2_H2_R1_H1

theorem OMA.solution : OMA.R_molecular_graph_global_rigidity_conjecture_R2_H2_R1.H1 :=
  fun _ G hn _ _ hrigid =>
    OMA.P_molecular_graph_global_rigidity_conjecture_R2_H2_R1_H1.four_connected_of_globally_rigid
      hn (OMA.S_molecular_graph_global_rigidity_conjecture.square G) hrigid
