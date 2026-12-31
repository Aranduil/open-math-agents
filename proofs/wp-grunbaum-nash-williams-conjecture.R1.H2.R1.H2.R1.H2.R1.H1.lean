import OMAReductions.R_wp_grunbaum_nash_williams_conjecture_R1_H2_R1_H2_R1_H2_R1

/-!
基于 Qiyuan Gu 的 Grünbaum–Nash-Williams 形式证明。
-- Source: https://github.com/fireflySentinel-experiments/wp-open-math-problem-llm-experiment/tree/e82b1d1a946eb6dc9b2e9f09ea427e180d38e438/grunbaum-nash-williams/lean
-- Source: https://github.com/lefttosolve2/open-math-agents/tree/2b50d9c72ac9542b4c96b67cf435c977102487cc/reductions
-- Credit: @Folqr (statement), @laurilehtinen (Lean 4.33.1 port in R2).
Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
R1 重新组织依赖，沿几何论证拆分证明。从高度函数的水平集构造简单闭曲线。
-/

-- === MOD 183: GNW.TorusTight ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
private lemma tight_cover_face_eq (τ : M.TorusCoords) {G : D → ℤ × ℤ}
    (hG : ∀ d, G (M.φ d) = G d + τ.ω d) {e e' : D} {w w' : ℤ × ℤ} (hf : M.face e = M.face e')
    (hw : w - G e = w' - G e') : τ.cover.face (e, w) = τ.cover.face (e', w') := by
  rw [M.face_eq_iff] at hf
  obtain ⟨k, hk⟩ := hf.exists_nat_pow_eq
  have key : ∀ j : ℕ, (τ.cover.φ ^ j) (e, w) = ((M.φ ^ j) e, w + (G ((M.φ ^ j) e) - G e)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Perm.mul_apply, ih, cover_φ_apply, pow_succ', Perm.mul_apply, hG]
      refine Prod.ext rfl ?_
      simp only
      abel
  apply (τ.cover.face_eq_iff _ _).2
  refine ⟨k, ?_⟩
  rw [zpow_natCast, key, hk]
  refine Prod.ext rfl ?_
  have : w' = w - G e + G e' := by rw [← sub_add_cancel w' (G e'), ← hw]
  simp only [this]
  abel
private lemma tight_det_list_sum (l : List (ℤ × ℤ)) (Y : ℤ × ℤ) :
    det l.sum Y = (l.map fun x => det x Y).sum := by
  induction l with
  | nil => simp [det_zero_left]
  | cons x l ih => simp [det_add_left, ih]
private lemma tight_cls_sup {A : Finset D} (hA : M.IsFamily A) {s : Finset (Finset D)}
    (hs : s ⊆ M.famCycles A) : τ.cls (s.sup id) = ∑ C ∈ s, τ.cls C := by
  classical
  have hdisj : (s : Set (Finset D)).PairwiseDisjoint id := by
    intro C hC C' hC' hne
    exact hA.famCycles_disjoint (hs hC) (hs hC') hne
  unfold cls
  rw [Finset.sup_eq_biUnion, Finset.sum_biUnion hdisj]
  rfl
theorem exists_tightCurve (hτ : τ.IsGood) (hM : M.IsTorus) {Y : ℤ × ℤ}
    (hY : Lattice.Primitive Y) {A B : Finset D} (hA : M.IsFamily A) (hB : M.IsFamily B)
    (hAmax : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Y ≤ det (τ.cls A) Y)
    (hBY : det (τ.cls B) Y = det (τ.cls A) Y) (hne : τ.cls B ≠ τ.cls A)
    (hpos : 0 < det (τ.cls A) Y) :
    ∃ n, ∃ S : M.VFCurve n, S.IsSimple ∧ ((n + 1 : ℕ) : ℤ) = det (τ.cls A) Y ∧
      τ.curveCls S = Y := by
  classical
  set N := det (τ.cls A) Y with hNdef
  set Smax : Finset (Finset D) :=
    Finset.univ.filter (fun A' => M.IsFamily A' ∧ det (τ.cls A') Y = N) with hSmax
  have hSne : Smax.Nonempty := ⟨A, by simp [hSmax, hA, hNdef]⟩
  obtain ⟨A₀, hA₀S, hmin⟩ := Smax.exists_min_image Finset.card hSne
  have hA₀ : M.IsFamily A₀ := (Finset.mem_filter.1 hA₀S).2.1
  have hA₀N : det (τ.cls A₀) Y = N := (Finset.mem_filter.1 hA₀S).2.2
  have hAmax₀ : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Y ≤ det (τ.cls A₀) Y := by
    intro A' hA'; rw [hA₀N]; exact hAmax A' hA'
  have hcycpos : ∀ C ∈ M.famCycles A₀, 0 < det (τ.cls C) Y := by
    intro C hC
    set s := (M.famCycles A₀).erase C with hs
    have hsub : s ⊆ M.famCycles A₀ := Finset.erase_subset _ _
    have hA₁ : M.IsFamily (s.sup id) := hA₀.sup_subset s hsub
    have hcls : τ.cls A₀ = τ.cls C + τ.cls (s.sup id) := by
      rw [tight_cls_sup hA₀ hsub, Finset.add_sum_erase _ _ hC]
      exact cls_eq_sum_famCycles hA₀
    have hlt : (s.sup id).card < A₀.card := by
      apply Finset.card_lt_card
      refine ⟨?_, ?_⟩
      · refine Finset.sup_le fun C' hC' => ?_
        exact (hA₀.mem_famCycles (hsub hC')).2
      · intro hsup
        obtain ⟨d, hd⟩ := (hA₀.mem_famCycles hC).1.2.1
        have hdA : d ∈ A₀ := (hA₀.mem_famCycles hC).2 hd
        have := hsup hdA
        rw [Finset.mem_sup] at this
        obtain ⟨C', hC's, hdC'⟩ := this
        have hne' : C' ≠ C := Finset.ne_of_mem_erase hC's
        exact Finset.disjoint_left.1 (hA₀.famCycles_disjoint (hsub hC's) hC hne') hdC' hd
    have hle := hAmax (s.sup id) hA₁
    have hneN : det (τ.cls (s.sup id)) Y ≠ N := by
      intro heq
      have hmem : s.sup id ∈ Smax := by simp [hSmax, hA₁, heq]
      exact absurd (hmin _ hmem) (not_le.2 hlt)
    have h2 : det (τ.cls A₀) Y = det (τ.cls C) Y + det (τ.cls (s.sup id)) Y := by
      rw [hcls, det_add_left]
    have h3 : det (τ.cls (s.sup id)) Y < N := lt_of_le_of_ne hle hneN
    linarith
  have hA₀ne : A₀.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    have : τ.cls (∅ : Finset D) = 0 := by simp [cls]
    rw [this, det_zero_left] at hA₀N
    omega
  obtain ⟨d₀, hd₀⟩ := hA₀ne
  set C₀ := M.famCycle A₀ d₀ with hC₀def
  have hC₀ : C₀ ∈ M.famCycles A₀ := Finset.mem_image_of_mem _ hd₀
  set p := τ.cls C₀ with hpdef
  have hprim : ∀ C ∈ M.famCycles A₀, Lattice.Primitive (τ.cls C) := by
    intro C hC
    rcases cls_cyc_primitive hτ (hA₀.mem_famCycles hC).1 with h0 | h1
    · have := hcycpos C hC
      rw [h0, det_zero_left] at this
      exact absurd this (lt_irrefl 0)
    · exact h1
  have hp : Lattice.Primitive p := hprim C₀ hC₀
  have hpY : 0 < det p Y := hcycpos C₀ hC₀
  have hall : ∀ C ∈ M.famCycles A₀, τ.cls C = p := by
    intro C hC
    by_cases hCC : C = C₀
    · rw [hCC]
    have hpar : det (τ.cls C) p = 0 :=
      det_cls_eq_zero_of_disjoint hτ (hA₀.mem_famCycles hC).1.1 (hA₀.mem_famCycles hC₀).1.1
        (hA₀.famCycles_vertex_disjoint hC hC₀ hCC)
    obtain ⟨t, ht⟩ := Lattice.eq_smul_of_det_eq_zero hp hpar
    have htpos : 0 < t := by
      have h1 := hcycpos C hC
      rw [ht] at h1
      have h2 : det (t • p) Y = t * det p Y := by
        simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [h2] at h1
      exact pos_of_mul_pos_left h1 hpY.le
    have hg := Lattice.gcd_smul_primitive htpos.le hp
    have hpC := hprim C hC
    rw [ht] at hpC
    unfold Lattice.Primitive at hpC
    rw [hpC] at hg
    rw [ht, ← hg]
    simp
  have hcyc : ∀ d ∈ A₀, ∑ e ∈ M.orb A₀ d, τ.ω e = p := by
    intro d hd
    have hmem : M.famCycle A₀ d ∈ M.famCycles A₀ := Finset.mem_image_of_mem _ hd
    have := hall _ hmem
    exact this
  have h7 : ∀ W : List M.Arc, M.IsSimpleClosedWalk A₀ W →
      0 ≤ (W.map fun a => det (M.arcCls τ.ω a) Y).sum := by
    intro W hW
    have hfam := hW.rewire_isFamily hA₀
    have hsum := hW.rewire_sum τ.ω τ.ω_α hA₀
    have hle := hAmax₀ _ hfam
    have hc : τ.cls (M.rewire A₀ W) = τ.cls A₀ - M.walkCls τ.ω W := hsum
    rw [hc, tdet_sub_left] at hle
    have : det (M.walkCls τ.ω W) Y = (W.map fun a => det (M.arcCls τ.ω a) Y).sum := by
      unfold walkCls
      rw [tight_det_list_sum, List.map_map]
      rfl
    linarith
  obtain ⟨P, hP⟩ := exists_arcPotential (M := M) (A := A₀) (fun a => det (M.arcCls τ.ω a) Y) h7
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  obtain ⟨h, hσ, hsh⟩ := exists_height hτ A₀ hA₀.balanced
  let T : τ.TightSetup :=
    { A := A₀
      hA := hA₀
      Y := Y
      p := p
      hp := hp
      hpY := hpY
      hcyc := hcyc
      hN := by rw [hA₀N]; exact hpos
      G := G
      hG := hG
      P := P
      hP := hP
      H := fun q => h (τ.cover.cornerFace q)
      H_σ := fun d z => hσ (d, z)
      H_face := fun d z d' z' hf hw => by
        show h (τ.cover.face (M.σ d, z)) = h (τ.cover.face (M.σ d', z'))
        rw [tight_cover_face_eq τ hG hf hw]
      H_shift := fun d z w => by
        show h (τ.cover.face (M.σ d, z + w)) = h (τ.cover.face (M.σ d, z)) + _
        rw [← hsh]
        rfl
      hsurj := hτ.2.1 Y (Lattice.Primitive.ne_zero hY) }
  obtain ⟨n₁, S₁, hS₁, hn₁⟩ := T.exists_curve
  have hn₁' : ((n₁ + 1 : ℕ) : ℤ) = N := by rw [hn₁]; exact hA₀N
  have hex : ∃ n, ∃ S : M.VFCurve n, τ.curveCls S = Y := ⟨n₁, S₁, hS₁⟩
  obtain ⟨S₀, hS₀⟩ := Nat.find_spec hex
  have hle : Nat.find hex ≤ n₁ := Nat.find_min' hex ⟨S₁, hS₁⟩
  have hwd := det_cls_curveCls_le hτ hA S₀
  rw [hS₀] at hwd
  have hn₀ : ((Nat.find hex + 1 : ℕ) : ℤ) = N := by
    have : (Nat.find hex : ℤ) ≤ n₁ := by exact_mod_cast hle
    push_cast at hn₁' ⊢
    omega
  refine ⟨Nat.find hex, S₀, ?_, hn₀, hS₀⟩
  exact isSimple_of_min τ hY (fun m S => det_cls_curveCls_le hτ hA S)
    (fun m S => det_cls_curveCls_le hτ hB S) hBY hne S₀ hS₀ hn₀
    (fun m S' hS' => Nat.find_min' hex ⟨S', hS'⟩)
theorem TightSetup.exists_tightCurve_X (T : τ.TightSetup) (hτ : τ.IsGood)
    (hY : Lattice.Primitive T.Y) {B : Finset D} (hB : M.IsFamily B)
    (hBY : det (τ.cls B) T.Y = det (τ.cls T.A) T.Y) (hne : τ.cls B ≠ τ.cls T.A) :
    ∃ n, ∃ S : M.VFCurve n, S.IsSimple ∧ ((n + 1 : ℕ) : ℤ) = det (τ.cls T.A) T.Y ∧
      τ.curveCls S = T.Y ∧
      (∀ i, ∃ o z, T.IsX o z ∧ S.vertex i = M.vert o) ∧
      (∀ o z, T.IsX o z → ∃ i, S.vertex i = M.vert o) := by
  obtain ⟨n, S, hS, hn, h1, h2⟩ := T.exists_curve_X
  exact ⟨n, S, isSimple_of_card τ hY (fun m S => det_cls_curveCls_le hτ T.hA S)
    (fun m S => det_cls_curveCls_le hτ hB S) hBY hne S hS hn, hn, hS, h1, h2⟩
end GNW.CMap.TorusCoords
end

open GNW CMap CMap.TorusCoords SimpleGraph

theorem OMA.solution : OMA.R_wp_grunbaum_nash_williams_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := @GNW.CMap.TorusCoords.exists_tightCurve
