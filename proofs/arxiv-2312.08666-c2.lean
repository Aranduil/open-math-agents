import OMAStatements.S_arxiv_2312_08666_c2
import Mathlib

/-!
Proof of `arxiv-2312.08666-c2`:
1. `predictedDimension = 4`: for `c = 0`, `rank = 0`; for `c ≠ 0`, `c • gram = diag(2c, -2c, -2c)`
   has rank 3 over `K = AlgebraicClosure (ZMod 3)` (char 3), so `2 ^ ((3 + 1) / 2) = 4`.
2. Lower bound (`4 ∈ simpleDimensions`): explicit `2 + 2`-dimensional supermodule over `K` with
   `central = 1` and block matrices `[[0, A_l], [B_l, 0]]` where `A_0 = B_0 = I`,
   `A_1 = diag(1, -1) = -B_1`, `A_2 = [[0, 1], [1, 0]] = -B_2`.
3. Upper bound (`∀ d ∈ simpleDimensions, d ≤ 4`): by Schur's lemma over algebraically closed `K`,
   `V.central` acts as a scalar `c • 1`. If `c = 0`, the odd operators strictly anticommute and
   square to `0`, so a nonzero homogeneous vector annihilated by all three spans a 1-dimensional
   graded submodule. If `c ≠ 0` and `a > 0`, pick a nonzero even eigenvector `v` of `odd 0 * odd 1`;
   then `span {v, odd 0 v, odd 2 v, odd 0 (odd 2 v)}` is a nonzero graded invariant submodule,
   hence equals `⊤`, giving `a + b ≤ 4`. If `a = 0`, all `odd l = 0`, so `a + b = 1 ≤ 4`.
-/

namespace OMA.P_arxiv_2312_08666_c2

open OMA.S_arxiv_2312_08666_c2

private lemma char_three_two_eq : (2 : K) = -1 := by
  have h3 : (3 : K) = 0 := by
    have h : (3 : ZMod 3) = 0 := rfl
    have hmap := congrArg (algebraMap (ZMod 3) K) h
    simpa [map_ofNat] using hmap
  linear_combination h3

private lemma two_ne_zero_K : (2 : K) ≠ 0 := by
  rw [char_three_two_eq]
  exact neg_ne_zero.mpr one_ne_zero

private lemma neg_two_eq_one_K : (-2 : K) = 1 := by
  rw [char_three_two_eq]; ring

private lemma predictedDimension_eq_four : predictedDimension = 4 := by
  classical
  have hrank_eq : ∀ c : K, c ≠ 0 → (c • gram).rank = 3 := by
    intro c hc
    have hsmul : c • gram = Matrix.diagonal ![c * 2, c * (-2), c * (-2)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [gram, Matrix.diagonal]
    rw [hsmul, Matrix.rank_diagonal]
    have hne : ∀ i : Fin 3, (![c * 2, c * (-2), c * (-2)] : Fin 3 → K) i ≠ 0 := by
      intro i; fin_cases i
      · exact mul_ne_zero hc two_ne_zero_K
      · exact mul_ne_zero hc (neg_ne_zero.mpr two_ne_zero_K)
      · exact mul_ne_zero hc (neg_ne_zero.mpr two_ne_zero_K)
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have hzero : Fintype.card {x : Fin 3 // (![c * 2, c * (-2), c * (-2)] : Fin 3 → K) x = 0} = 0 :=
      Fintype.card_eq_zero_iff.mpr ⟨fun ⟨i, hi⟩ => hne i hi⟩
    rw [hzero]
  have hr0 : (0 : Mat 1).rank = 0 := by simp
  have hset : Set.range (fun c : K =>
      3 ^ (((0 : Mat 1).rank + 1) / 2) * 2 ^ (((c • gram).rank + 1) / 2)) = {1, 4} := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, hr0]
    constructor
    · rintro ⟨c, rfl⟩
      by_cases hc : c = 0
      · left; subst hc; simp
      · right; rw [hrank_eq c hc]; norm_num
    · rintro (rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by rw [hrank_eq 1 one_ne_zero]; norm_num⟩
  unfold predictedDimension
  rw [hset]
  change sSup ({1, 4} : Set ℕ) = 4
  exact IsGreatest.csSup_eq ⟨by simp, by rintro x (rfl | rfl) <;> norm_num⟩

private noncomputable def m0 : Mat 4 :=
  !![0, 0, 1, 0;
     0, 0, 0, 1;
     1, 0, 0, 0;
     0, 1, 0, 0]

private noncomputable def m1 : Mat 4 :=
  !![0, 0, 1, 0;
     0, 0, 0, -1;
     -1, 0, 0, 0;
     0, 1, 0, 0]

private noncomputable def m2 : Mat 4 :=
  !![0, 0, 0, 1;
     0, 0, 1, 0;
     0, -1, 0, 0;
     -1, 0, 0, 0]

private noncomputable def witnessRep : Rep 2 2 where
  central := 1
  odd := ![m0, m1, m2]
  central_cross := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  odd_flip := by
    intro l i j h
    fin_cases l <;> fin_cases i <;> fin_cases j <;> simp_all [m0, m1, m2]
  central_comm := by intro l; simp
  odd_bracket := by
    intro l r
    fin_cases l <;> fin_cases r <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
        Matrix.diagonal_apply, Matrix.one_apply, Fin.sum_univ_four, m0, m1, m2, gram,
        Matrix.head_cons, Matrix.tail_cons, smul_eq_mul,
        ↓reduceIte, Fin.reduceEq, mul_zero, mul_one, mul_neg,
        add_zero, zero_add, neg_zero, neg_neg] <;> ring

private lemma witnessRep_simple : witnessRep.Simple := by
  refine ⟨by norm_num, fun S hgrad _ hodd => ?_⟩
  by_cases hbot : S = ⊥
  · exact Or.inl hbot
  · right
    rw [Submodule.eq_top_iff']
    obtain ⟨w, hwS, hwne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    -- First obtain a nonzero even vector in `S`
    have hex_even : ∃ v ∈ S, v 2 = 0 ∧ v 3 = 0 ∧ (v 0 ≠ 0 ∨ v 1 ≠ 0) := by
      let ve := keepEven 2 w
      have hve : ve ∈ S := hgrad w hwS
      by_cases h : ve 0 ≠ 0 ∨ ve 1 ≠ 0
      · exact ⟨ve, hve, by simp [ve, keepEven], by simp [ve, keepEven], h⟩
      · push Not at h
        have h23 : w 2 ≠ 0 ∨ w 3 ≠ 0 := by
          by_contra h0; push Not at h0
          apply hwne; ext i; fin_cases i
          · simpa [ve, keepEven] using h.1
          · simpa [ve, keepEven] using h.2
          · exact h0.1
          · exact h0.2
        refine ⟨m0.mulVec (w - ve), hodd 0 _ (S.sub_mem hwS hve), ?_, ?_, ?_⟩
        · simp [m0, ve, keepEven, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        · simp [m0, ve, keepEven, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        · simpa [m0, ve, keepEven, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h23
    obtain ⟨v, hvS, hv2, hv3, hvne⟩ := hex_even
    -- Apply `m0 * m1 = diag(-1, 1, 1, -1)` to isolate `e0` or `e1`
    have hv'S : m0.mulVec (m1.mulVec v) ∈ S := hodd 0 _ (hodd 1 _ hvS)
    have hdiag : ∀ i : Fin 4, (m0.mulVec (m1.mulVec v)) i =
        ![-v 0, v 1, v 2, -v 3] i := by
      intro i; fin_cases i <;>
        simp [m0, m1, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    let e0 : Fin 4 → K := ![1, 0, 0, 0]
    let e1 : Fin 4 → K := ![0, 1, 0, 0]
    let e2 : Fin 4 → K := ![0, 0, 1, 0]
    let e3 : Fin 4 → K := ![0, 0, 0, 1]
    have he0_or_e1 : e0 ∈ S ∨ e1 ∈ S := by
      rcases hvne with hv0 | hv1
      · left
        have hsub : v - m0.mulVec (m1.mulVec v) ∈ S := S.sub_mem hvS hv'S
        have heq : v - m0.mulVec (m1.mulVec v) = (2 * v 0) • e0 := by
          ext i; simp only [Pi.sub_apply, hdiag, Pi.smul_apply, smul_eq_mul]; fin_cases i <;> (simp [hv2, hv3, e0]; try ring)
        rw [heq] at hsub
        have hsc : (2 * v 0)⁻¹ • ((2 * v 0) • e0) ∈ S := S.smul_mem _ hsub
        rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero_K hv0), one_smul] at hsc
      · right
        have hadd : v + m0.mulVec (m1.mulVec v) ∈ S := S.add_mem hvS hv'S
        have heq : v + m0.mulVec (m1.mulVec v) = (2 * v 1) • e1 := by
          ext i; simp only [Pi.add_apply, hdiag, Pi.smul_apply, smul_eq_mul]; fin_cases i <;> (simp [hv2, hv3, e1]; try ring)
        rw [heq] at hadd
        have hsc : (2 * v 1)⁻¹ • ((2 * v 1) • e1) ∈ S := S.smul_mem _ hadd
        rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero_K hv1), one_smul] at hsc
    -- `m0 * m2` swaps `e0` and `±e1`
    have hm02_e0 : m0.mulVec (m2.mulVec e0) = -e1 := by
      ext i; fin_cases i <;> simp [m0, m2, e0, e1, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have hm02_e1 : m0.mulVec (m2.mulVec e1) = -e0 := by
      ext i; fin_cases i <;> simp [m0, m2, e0, e1, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have hboth : e0 ∈ S ∧ e1 ∈ S := by
      rcases he0_or_e1 with h0 | h1
      · refine ⟨h0, ?_⟩
        have := hodd 0 _ (hodd 2 _ h0)
        rw [show witnessRep.odd 0 = m0 from rfl, show witnessRep.odd 2 = m2 from rfl, hm02_e0] at this
        simpa using S.neg_mem this
      · refine ⟨?_, h1⟩
        have := hodd 0 _ (hodd 2 _ h1)
        rw [show witnessRep.odd 0 = m0 from rfl, show witnessRep.odd 2 = m2 from rfl, hm02_e1] at this
        simpa using S.neg_mem this
    have he2 : e2 ∈ S := by
      have := hodd 0 _ hboth.1
      have heq : m0.mulVec e0 = e2 := by
        ext i; fin_cases i <;> simp [m0, e0, e2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      rwa [show witnessRep.odd 0 = m0 from rfl, heq] at this
    have he3 : e3 ∈ S := by
      have := hodd 0 _ hboth.2
      have heq : m0.mulVec e1 = e3 := by
        ext i; fin_cases i <;> simp [m0, e1, e3, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      rwa [show witnessRep.odd 0 = m0 from rfl, heq] at this
    intro x
    have hx : x = x 0 • e0 + x 1 • e1 + x 2 • e2 + x 3 • e3 := by
      ext i; fin_cases i <;> simp [e0, e1, e2, e3]
    rw [hx]
    exact S.add_mem (S.add_mem (S.add_mem (S.smul_mem _ hboth.1) (S.smul_mem _ hboth.2))
      (S.smul_mem _ he2)) (S.smul_mem _ he3)

private lemma rep_dim_le_four {a b : ℕ} (V : Rep a b) (hS : V.Simple) : a + b ≤ 4 := by
  have hpos : 0 < a + b := hS.1
  have : Nonempty (Fin (a + b)) := ⟨⟨0, hpos⟩⟩
  have : Nontrivial (Fin (a + b) → K) := inferInstance
  -- Schur's lemma for `V.central`: it acts as a scalar `c • 1`.
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue V.central.toLin'
  let E : Submodule K (Fin (a + b) → K) := LinearMap.ker (V.central.toLin' - c • LinearMap.id)
  have hE_ne : E ≠ ⊥ := by
    intro hbot
    have heq : Module.End.genEigenspace V.central.toLin' c 1 = E := by
      rw [Module.End.genEigenspace_one]
      ext x
      simp [E]
    exact hc (heq.trans hbot)
  have hE_grad : ∀ v ∈ E, keepEven a v ∈ E := by
    intro v hv
    have hv' : V.central.mulVec v = c • v := by
      have := LinearMap.mem_ker.mp hv
      simpa [sub_eq_zero, Matrix.toLin'_apply] using this
    refine LinearMap.mem_ker.mpr ?_
    simp only [LinearMap.sub_apply, Matrix.toLin'_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero]
    ext i
    simp only [Matrix.mulVec, dotProduct, keepEven, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i.val < a
    · simp only [hi, ↓reduceIte]
      have hsum : ∑ j : Fin (a + b), V.central i j * (if j.val < a then v j else 0) =
          ∑ j : Fin (a + b), V.central i j * v j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j.val < a
        · simp [hj]
        · have := V.central_cross i j (by simp [hi, hj]); simp [hj, this]
      rw [hsum]
      simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using congrFun hv' i
    · simp only [hi, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j.val < a
      · have := V.central_cross i j (by simp [hi, hj]); simp [hj, this]
      · simp [hj]
  have hE_cent : ∀ v ∈ E, V.central.mulVec v ∈ E := by
    intro v hv
    have hv' : V.central.mulVec v = c • v := by
      simpa [sub_eq_zero, Matrix.toLin'_apply] using LinearMap.mem_ker.mp hv
    rw [hv']; exact E.smul_mem c hv
  have hE_odd : ∀ l v, v ∈ E → (V.odd l).mulVec v ∈ E := by
    intro l v hv
    have hv' : V.central.mulVec v = c • v := by
      simpa [sub_eq_zero, Matrix.toLin'_apply] using LinearMap.mem_ker.mp hv
    refine LinearMap.mem_ker.mpr ?_
    simp only [LinearMap.sub_apply, Matrix.toLin'_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero]
    rw [Matrix.mulVec_mulVec, V.central_comm l, ← Matrix.mulVec_mulVec, hv', Matrix.mulVec_smul]
  have hE_top : E = ⊤ := (hS.2 E hE_grad hE_cent hE_odd).resolve_left hE_ne
  have hcent : V.central = c • 1 := by
    ext i j
    have hv : (Pi.single j (1 : K) : Fin (a + b) → K) ∈ E := by rw [hE_top]; trivial
    have hveq : V.central.mulVec (Pi.single j 1) = c • Pi.single j 1 := by
      simpa [sub_eq_zero, Matrix.toLin'_apply] using LinearMap.mem_ker.mp hv
    simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using congrFun hveq i
  -- Odd parity helpers
  let isEven (v : Fin (a + b) → K) : Prop := ∀ i, ¬ i.val < a → v i = 0
  let isOdd (v : Fin (a + b) → K) : Prop := ∀ i, i.val < a → v i = 0
  have hke_even : ∀ v, isEven v → keepEven a v = v := by
    intro v hv; ext i; by_cases hi : i.val < a
    · simp [keepEven, hi]
    · simp [keepEven, hi, hv i hi]
  have hke_odd : ∀ v, isOdd v → keepEven a v = 0 := by
    intro v hv; ext i; by_cases hi : i.val < a
    · simp [keepEven, hi, hv i hi]
    · simp [keepEven, hi]
  have hodd_eo : ∀ l v, isEven v → isOdd ((V.odd l).mulVec v) := by
    intro l v hv i hi
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j.val < a
    · simp [V.odd_flip l i j (by simp [hi, hj])]
    · simp [hv j hj]
  have hodd_oe : ∀ l v, isOdd v → isEven ((V.odd l).mulVec v) := by
    intro l v hv i hi
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j.val < a
    · simp [hv j hj]
    · simp [V.odd_flip l i j (by simp [hi, hj])]
  have hspan_le_one : ∀ v : Fin (a + b) → K, v ≠ 0 → (isEven v ∨ isOdd v) →
      (∀ l, (V.odd l).mulVec v = 0) → a + b ≤ 4 := by
    intro v hv hpar hkill
    let W : Submodule K (Fin (a + b) → K) := Submodule.span K {v}
    have hW_top : W = ⊤ := (hS.2 W
      (fun w hw => by
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hw
        rcases hpar with he | ho
        · have : keepEven a (t • v) = t • v := by
            ext i; by_cases hi : i.val < a
            · simp [keepEven, hi]
            · simp [keepEven, hi, he i hi]
          rw [this]; exact hw
        · have : keepEven a (t • v) = 0 := by
            ext i; by_cases hi : i.val < a
            · simp [keepEven, hi, ho i hi]
            · simp [keepEven, hi]
          rw [this]; exact W.zero_mem)
      (fun w hw => by rw [hcent, Matrix.smul_mulVec, Matrix.one_mulVec]; exact W.smul_mem c hw)
      (fun l w hw => by
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hw
        rw [Matrix.mulVec_smul, hkill l, smul_zero]; exact W.zero_mem)).resolve_left
      (fun hbot => hv (by have : v ∈ W := Submodule.subset_span (Set.mem_singleton v); rwa [hbot] at this))
    have hle : Module.finrank K W ≤ 1 := by
      simpa [W] using (finrank_span_le_card ({v} : Set (Fin (a + b) → K)))
    rw [hW_top, finrank_top, Module.finrank_pi, Fintype.card_fin] at hle
    omega
  -- Case `a = 0`: every `V.odd l = 0`!
  by_cases ha0 : a = 0
  · subst ha0
    let e : Fin (0 + b) → K := Pi.single ⟨0, hpos⟩ 1
    exact hspan_le_one e (fun h => (one_ne_zero : (1 : K) ≠ 0) (by simpa [e] using congrFun h ⟨0, hpos⟩))
      (Or.inr (fun i hi => by omega))
      (fun l => by ext i; simp [Matrix.mulVec, dotProduct, V.odd_flip l])
  -- Now `0 < a`!
  have hapos : 0 < a := Nat.pos_of_ne_zero ha0
  -- Bracket identities with `central = c • 1`
  have hsq0 : ∀ v, (V.odd 0).mulVec ((V.odd 0).mulVec v) = c • v := by
    intro v
    have h := V.odd_bracket 0 0
    rw [hcent] at h
    have h2 : (2 : K) • (V.odd 0 * V.odd 0) = (2 * c) • 1 := by
      have : V.odd 0 * V.odd 0 + V.odd 0 * V.odd 0 = (2 : K) • (V.odd 0 * V.odd 0) := by
        ext i j; simp; ring
      rw [← this, h]; ext i j; simp [gram]; ring
    have hmul : V.odd 0 * V.odd 0 = c • 1 := by
      have := congrArg ((2 : K)⁻¹ • ·) h2
      simpa [smul_smul, ← mul_assoc, inv_mul_cancel₀ two_ne_zero_K] using this
    rw [Matrix.mulVec_mulVec, hmul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hanti : ∀ l r v, l ≠ r →
      (V.odd l).mulVec ((V.odd r).mulVec v) = -(V.odd r).mulVec ((V.odd l).mulVec v) := by
    intro l r v hne
    have h := V.odd_bracket l r
    have hg : gram l r = 0 := by fin_cases l <;> fin_cases r <;> simp_all [gram]
    rw [hg, zero_smul] at h
    have hm : V.odd l * V.odd r = -(V.odd r * V.odd l) := eq_neg_of_add_eq_zero_left h
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hm, Matrix.neg_mulVec]
  by_cases hc0 : c = 0
  · subst hc0
    have hsq : ∀ l v, (V.odd l).mulVec ((V.odd l).mulVec v) = 0 := by
      intro l v
      have h := V.odd_bracket l l
      rw [hcent, zero_smul, smul_zero] at h
      have h2 : (2 : K) • (V.odd l * V.odd l) = 0 := by
        have : V.odd l * V.odd l + V.odd l * V.odd l = (2 : K) • (V.odd l * V.odd l) := by
          ext i j; simp; ring
        rw [← this, h]
      have hm : V.odd l * V.odd l = 0 := by
        have := congrArg ((2 : K)⁻¹ • ·) h2
        simpa [smul_smul, inv_mul_cancel₀ two_ne_zero_K] using this
      rw [Matrix.mulVec_mulVec, hm, Matrix.zero_mulVec]
    let e0 : Fin (a + b) → K := Pi.single ⟨0, by omega⟩ 1
    have he0_ne : e0 ≠ 0 := fun h => (one_ne_zero : (1 : K) ≠ 0) (by simpa [e0] using congrFun h ⟨0, by omega⟩)
    have he0_ev : isEven e0 := fun i hi => by
      simp [e0, Pi.single_apply, Fin.ext_iff]; omega
    -- Walk up by applying `odd 0`, `odd 1`, `odd 2` until all kill it!
    let v0 := e0
    by_cases h0 : ∀ l, (V.odd l).mulVec v0 = 0
    · exact hspan_le_one v0 he0_ne (Or.inl he0_ev) h0
    · push Not at h0; obtain ⟨l1, hl1⟩ := h0
      let v1 := (V.odd l1).mulVec v0
      have hv1_od : isOdd v1 := hodd_eo l1 v0 he0_ev
      by_cases h1 : ∀ l, (V.odd l).mulVec v1 = 0
      · exact hspan_le_one v1 hl1 (Or.inr hv1_od) h1
      · push Not at h1; obtain ⟨l2, hl2⟩ := h1
        let v2 := (V.odd l2).mulVec v1
        have hv2_ev : isEven v2 := hodd_oe l2 v1 hv1_od
        have hl21 : l2 ≠ l1 := fun he => hl2 (by subst he; exact hsq l2 v0)
        by_cases h2 : ∀ l, (V.odd l).mulVec v2 = 0
        · exact hspan_le_one v2 hl2 (Or.inl hv2_ev) h2
        · push Not at h2; obtain ⟨l3, hl3⟩ := h2
          let v3 := (V.odd l3).mulVec v2
          have hv3_od : isOdd v3 := hodd_eo l3 v2 hv2_ev
          have hl32 : l3 ≠ l2 := fun he => hl3 (by subst he; exact hsq l3 v1)
          have hl31 : l3 ≠ l1 := fun he => hl3 (by
            subst he; show (V.odd l3).mulVec ((V.odd l2).mulVec ((V.odd l3).mulVec v0)) = 0
            rw [hanti l3 l2 _ hl32, hsq l3 v0, Matrix.mulVec_zero, neg_zero])
          refine hspan_le_one v3 hl3 (Or.inr hv3_od) (fun l => ?_)
          have hmem : l = l1 ∨ l = l2 ∨ l = l3 := by
            have h21 : l2.val ≠ l1.val := fun h => hl21 (Fin.ext h)
            have h32 : l3.val ≠ l2.val := fun h => hl32 (Fin.ext h)
            have h31 : l3.val ≠ l1.val := fun h => hl31 (Fin.ext h)
            have : l.val = l1.val ∨ l.val = l2.val ∨ l.val = l3.val := by omega
            rcases this with h | h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Or.inl (Fin.ext h))
            · exact Or.inr (Or.inr (Fin.ext h))
          rcases hmem with rfl | rfl | rfl
          · show (V.odd l).mulVec ((V.odd l3).mulVec ((V.odd l2).mulVec ((V.odd l).mulVec v0))) = 0
            rw [hanti l l3 _ hl31.symm, hanti l l2 _ hl21.symm, hsq l v0]
            simp
          · show (V.odd l).mulVec ((V.odd l3).mulVec ((V.odd l).mulVec v1)) = 0
            rw [hanti l l3 _ hl32.symm, hsq l v1, Matrix.mulVec_zero, neg_zero]
          · exact hsq l v2
  -- Now `c ≠ 0` and `0 < a`! Find an even eigenvector of `odd 0 * odd 1`.
  let evenSub : Submodule K (Fin (a + b) → K) :=
    { carrier := {v | isEven v}
      add_mem' := fun hv hw i hi => by simp [hv i hi, hw i hi]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun t v hv i hi => by simp [hv i hi] }
  have : Nontrivial evenSub := by
    refine ⟨⟨⟨Pi.single ⟨0, by omega⟩ 1, fun i hi => by simp [Pi.single_apply, Fin.ext_iff]; omega⟩, 0, ?_⟩⟩
    intro h
    have := congrFun (congrArg Subtype.val h) ⟨0, by omega⟩
    simp at this
  let T : Module.End K evenSub :=
    { toFun := fun v => ⟨(V.odd 0).mulVec ((V.odd 1).mulVec v.1), hodd_oe 0 _ (hodd_eo 1 _ v.2)⟩
      map_add' := fun u v => Subtype.ext (by simp [Matrix.mulVec_add])
      map_smul' := fun t v => Subtype.ext (by simp [Matrix.mulVec_smul]) }
  obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue T
  obtain ⟨⟨v, hv_ev⟩, hv_eig, hv_ne⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hlam
  have hv01 : (V.odd 0).mulVec ((V.odd 1).mulVec v) = lam • v := by
    rw [Module.End.genEigenspace_one] at hv_eig
    have hact := LinearMap.mem_ker.mp hv_eig
    simpa [T, sub_eq_zero] using congrArg Subtype.val hact
  have hv_ne' : v ≠ 0 := fun h => hv_ne (Subtype.ext h)
  -- Express `odd 1 v` in terms of `odd 0 v`: `odd 0 (odd 0 (odd 1 v)) = c • odd 1 v`!
  have h1v : (V.odd 1).mulVec v = (c⁻¹ * lam) • (V.odd 0).mulVec v := by
    have h1 := hsq0 ((V.odd 1).mulVec v)
    rw [hv01, Matrix.mulVec_smul] at h1
    have h2 := congrArg (c⁻¹ • ·) h1
    simpa [smul_smul, inv_mul_cancel₀ hc0, one_smul] using h2.symm
  let μ : K := c⁻¹ * lam
  let g0 := v
  let g1 := (V.odd 0).mulVec v
  let g2 := (V.odd 2).mulVec v
  let g3 := (V.odd 0).mulVec ((V.odd 2).mulVec v)
  let W : Submodule K (Fin (a + b) → K) := Submodule.span K {g0, g1, g2, g3}
  have hg0 : g0 ∈ W := Submodule.subset_span (by simp)
  have hg1 : g1 ∈ W := Submodule.subset_span (by simp)
  have hg2 : g2 ∈ W := Submodule.subset_span (by simp)
  have hg3 : g3 ∈ W := Submodule.subset_span (by simp)
  have hsq2 : V.odd 2 * V.odd 2 = (-c) • 1 := by
    have h := V.odd_bracket 2 2; rw [hcent] at h
    have h2 : (2 : K) • (V.odd 2 * V.odd 2) = (2 * (-c)) • 1 := by
      have : V.odd 2 * V.odd 2 + V.odd 2 * V.odd 2 = (2 : K) • (V.odd 2 * V.odd 2) := by
        ext i j; simp; ring
      rw [← this, h]; ext i j; simp [gram]; ring
    have := congrArg ((2 : K)⁻¹ • ·) h2
    simpa [smul_smul, ← mul_assoc, inv_mul_cancel₀ two_ne_zero_K] using this
  have hW_top : W = ⊤ := (hS.2 W
    (fun w hw => by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro x (rfl | rfl | rfl | rfl)
        · rw [hke_even g0 hv_ev]; exact hg0
        · rw [hke_odd g1 (hodd_eo 0 v hv_ev)]; exact W.zero_mem
        · rw [hke_odd g2 (hodd_eo 2 v hv_ev)]; exact W.zero_mem
        · rw [hke_even g3 (hodd_oe 0 _ (hodd_eo 2 v hv_ev))]; exact hg3
      · have hz : keepEven a (0 : Fin (a + b) → K) = 0 := by ext i; by_cases hi : i.val < a <;> simp [keepEven, hi]
        rw [hz]; exact W.zero_mem
      · intro x y _ _ hx hy
        have : keepEven a (x + y) = keepEven a x + keepEven a y := by
          ext i; by_cases hi : i.val < a <;> simp [keepEven, hi]
        rw [this]; exact W.add_mem hx hy
      · intro t x _ hx
        have : keepEven a (t • x) = t • keepEven a x := by
          ext i; by_cases hi : i.val < a <;> simp [keepEven, hi]
        rw [this]; exact W.smul_mem t hx)
    (fun w hw => by rw [hcent, Matrix.smul_mulVec, Matrix.one_mulVec]; exact W.smul_mem c hw)
    (fun l w hw => by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · intro x hx; rcases hx with h | h | h | h <;> rw [h] <;> fin_cases l
        · exact hg1
        · change (V.odd 1).mulVec v ∈ W; rw [h1v]; exact W.smul_mem μ hg1
        · exact hg2
        · change (V.odd 0).mulVec ((V.odd 0).mulVec v) ∈ W; rw [hsq0 v]; exact W.smul_mem c hg0
        · change (V.odd 1).mulVec ((V.odd 0).mulVec v) ∈ W
          rw [hanti 1 0 v (by decide), hv01]; exact W.neg_mem (W.smul_mem lam hg0)
        · change (V.odd 2).mulVec ((V.odd 0).mulVec v) ∈ W
          rw [hanti 2 0 v (by decide)]; exact W.neg_mem hg3
        · exact hg3
        · change (V.odd 1).mulVec ((V.odd 2).mulVec v) ∈ W
          rw [hanti 1 2 v (by decide), h1v, Matrix.mulVec_smul, hanti 2 0 v (by decide),
              smul_neg, neg_neg]
          exact W.smul_mem μ hg3
        · change (V.odd 2).mulVec ((V.odd 2).mulVec v) ∈ W
          rw [Matrix.mulVec_mulVec, hsq2, Matrix.smul_mulVec, Matrix.one_mulVec]
          exact W.smul_mem (-c) hg0
        · change (V.odd 0).mulVec ((V.odd 0).mulVec ((V.odd 2).mulVec v)) ∈ W
          rw [hsq0]; exact W.smul_mem c hg2
        · change (V.odd 1).mulVec ((V.odd 0).mulVec ((V.odd 2).mulVec v)) ∈ W
          rw [hanti 1 0 _ (by decide), hanti 1 2 v (by decide), h1v, Matrix.mulVec_smul,
              hanti 2 0 v (by decide), Matrix.mulVec_neg, Matrix.mulVec_smul, Matrix.mulVec_neg,
              hsq0 ((V.odd 2).mulVec v)]
          simpa [smul_neg, smul_smul] using W.neg_mem (W.smul_mem (μ * c) hg2)
        · change (V.odd 2).mulVec ((V.odd 0).mulVec ((V.odd 2).mulVec v)) ∈ W
          rw [hanti 2 0 _ (by decide),
              show (V.odd 2).mulVec ((V.odd 2).mulVec v) = (-c) • v by
                rw [Matrix.mulVec_mulVec, hsq2, Matrix.smul_mulVec, Matrix.one_mulVec],
              Matrix.mulVec_smul]
          exact W.neg_mem (W.smul_mem (-c) hg1)
      · rw [Matrix.mulVec_zero]; exact W.zero_mem
      · intro x y _ _ hx hy; rw [Matrix.mulVec_add]; exact W.add_mem hx hy
      · intro t x _ hx; rw [Matrix.mulVec_smul]; exact W.smul_mem t hx)).resolve_left
    (fun hbot => hv_ne' (by rwa [hbot] at hg0))
  classical
  have hle : Module.finrank K W ≤ ({g0, g1, g2, g3} : Set (Fin (a + b) → K)).toFinset.card := by
    simpa [W] using finrank_span_le_card ({g0, g1, g2, g3} : Set (Fin (a + b) → K))
  have hcard : ({g0, g1, g2, g3} : Set (Fin (a + b) → K)).toFinset.card ≤ 4 := by
    simp only [Set.toFinset_insert, Set.toFinset_singleton]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (by simp)))))
  rw [hW_top, finrank_top, Module.finrank_pi, Fintype.card_fin] at hle
  exact hle.trans hcard

end OMA.P_arxiv_2312_08666_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_08666_c2.main := by
  rw [OMA.P_arxiv_2312_08666_c2.predictedDimension_eq_four]
  refine ⟨⟨2, 2, OMA.P_arxiv_2312_08666_c2.witnessRep, OMA.P_arxiv_2312_08666_c2.witnessRep_simple, rfl⟩, ?_⟩
  rintro d ⟨a, b, V, hS, rfl⟩
  exact OMA.P_arxiv_2312_08666_c2.rep_dim_le_four V hS
