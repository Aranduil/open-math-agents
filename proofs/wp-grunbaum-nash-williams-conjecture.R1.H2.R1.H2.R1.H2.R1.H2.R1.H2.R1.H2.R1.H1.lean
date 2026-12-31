import OMAReductions.R_wp_grunbaum_nash_williams_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
基于 Qiyuan Gu 的 Grünbaum–Nash-Williams 形式证明。
-- Source: https://github.com/fireflySentinel-experiments/wp-open-math-problem-llm-experiment/tree/e82b1d1a946eb6dc9b2e9f09ea427e180d38e438/grunbaum-nash-williams/lean
-- Source: https://github.com/lefttosolve2/open-math-agents/tree/2b50d9c72ac9542b4c96b67cf435c977102487cc/reductions
-- Credit: @Folqr (statement), @laurilehtinen (Lean 4.33.1 port in R2).
Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
R1 重新组织依赖，沿几何论证拆分证明。在万有覆盖的条带中构造短弧。
-/

-- === MOD 189: GNW.TorusFiveShortCross ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
public def fsWch (L : List D) (x : D) : ℤ := (L.map fun d => if x = d then (1 : ℤ) else 0).sum
lemma fsWch_cons (d : D) (L : List D) (x : D) :
    fsWch (d :: L) x = (if x = d then 1 else 0) + fsWch L x := by
  simp only [fsWch, List.map_cons, List.sum_cons]
lemma fs_ite_α_eq (x d : D) :
    (if M.α x = d then (1 : ℤ) else 0) = if x = M.α d then 1 else 0 := by
  by_cases h : x = M.α d
  · subst h; simp [M.α_α]
  · rw [if_neg h, if_neg]
    intro h'
    apply h
    rw [← h', M.α_α]
lemma fs_ite_eq_comm {β : Type*} [DecidableEq β] (a b : β) :
    (if a = b then (1 : ℤ) else 0) = if b = a then 1 else 0 := by
  by_cases h : a = b
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]
lemma fsSum_rev_α {β : Type*} [AddCommGroup β] (L : List D) (g : D → β)
    (hg : ∀ d, g (M.α d) = -g d) : ((L.reverse.map M.α).map g).sum = -(L.map g).sum := by
  rw [List.map_map, List.map_reverse, List.sum_reverse]
  induction L with
  | nil => simp
  | cons d L ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, hg, ih]
    abel
lemma fsFlowN_wch_cons (d : D) (L : List D) (x : D) :
    M.flowN (fsWch (d :: L)) x =
      ((if x = d then 1 else 0) - (if x = M.α d then 1 else 0)) + M.flowN (fsWch L) x := by
  simp only [flowN, fsWch_cons, fs_ite_α_eq]
  ring
lemma fsWch_bd : ∀ {u w : M.Vertex} {L : List D}, M.IsVWalk u L w → ∀ v : M.Vertex,
    ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flowN (fsWch L) d =
      (if v = u then 1 else 0) - (if v = w then 1 else 0)
  | u, w, [], h, v => by
    simp only [isVWalk_nil] at h
    subst h
    simp [flowN, fsWch]
  | u, w, d :: L, h, v => by
    simp only [isVWalk_cons] at h
    have ih := fsWch_bd h.2 v
    rw [Finset.sum_congr rfl fun x _ => fsFlowN_wch_cons d L x, Finset.sum_add_distrib, ih,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have e : M.vert (M.α d) = M.head d := rfl
    rw [e, h.1, fs_ite_eq_comm u v, fs_ite_eq_comm (M.head d) v]
    ring
lemma fsPairN_wch (τ : M.TorusCoords) : ∀ L : List D, τ.pairN (fsWch L) = (L.map τ.ω).sum
  | [] => by simp [TorusCoords.pairN, fsWch]
  | d :: L => by
    have ih := fsPairN_wch τ L
    unfold TorusCoords.pairN at ih ⊢
    simp only [fsWch_cons, add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, ih, List.map_cons, List.sum_cons]
lemma fsLsum_range {β : Type*} [AddCommMonoid β] (f : ℕ → β) :
    ∀ m, ((List.range m).map f).sum = ∑ j ∈ Finset.range m, f j
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, fsLsum_range f m, Finset.sum_range_succ]
    simp
lemma fsIsVWalk_phi (d : D) : ∀ m : ℕ,
    M.IsVWalk (M.vert d) ((List.range m).map fun t => (M.φ ^ t) d) (M.vert ((M.φ ^ m) d))
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.map_append]
    refine (fsIsVWalk_phi d m).append ?_
    show M.IsVWalk _ [(M.φ ^ m) d] _
    refine ⟨rfl, ?_⟩
    show M.head ((M.φ ^ m) d) = M.vert ((M.φ ^ (m + 1)) d)
    rw [pow_succ', Perm.mul_apply, φ_apply, vert_σ]
    rfl
namespace VFCurve
variable {n : ℕ} (S : M.VFCurve n)
public def fsMu (d : D) : ℤ := ∑ i, if d ∈ S.sector i then 1 else 0
public def fsCpt (d : D) : ℤ := S.fsMu d - S.fsMu (M.α d)
public def fsCr (L : List D) : ℤ := (L.map S.fsCpt).sum
lemma fsMu_nonneg (d : D) : 0 ≤ S.fsMu d :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
lemma fsCpt_α (d : D) : S.fsCpt (M.α d) = -S.fsCpt d := by
  simp only [fsCpt, M.α_α]; ring
@[simp] lemma fsCr_nil : S.fsCr [] = 0 := rfl
lemma fsCr_cons (d : D) (L : List D) : S.fsCr (d :: L) = S.fsCpt d + S.fsCr L := by
  simp [fsCr]
lemma fsCr_append (L L' : List D) : S.fsCr (L ++ L') = S.fsCr L + S.fsCr L' := by
  simp [fsCr, List.map_append, List.sum_append]
lemma fsCr_reverse (L : List D) : S.fsCr (L.reverse.map M.α) = -S.fsCr L := by
  unfold fsCr
  exact sum_reverse_map_α L S.fsCpt S.fsCpt_α
lemma fsCrossingN_eq (f : D → ℤ) : S.crossingN f = ∑ d, S.fsMu d * f d := by
  unfold crossingN fsMu
  simp only [Finset.sum_mul, boole_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_mem, Finset.univ_inter]
lemma fsCrossingN_wch : ∀ L : List D, S.crossingN (M.flowN (fsWch L)) = S.fsCr L
  | [] => by
    rw [fsCrossingN_eq]
    simp [flowN, fsWch, fsCr]
  | d :: L => by
    have ih := fsCrossingN_wch L
    rw [fsCrossingN_eq] at ih ⊢
    rw [fsCr_cons, ← ih]
    simp only [fsFlowN_wch_cons, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      mul_boole, Finset.sum_ite_eq', Finset.mem_univ, if_true, fsCpt]
theorem fsCr_eq_of_walks (τ : M.TorusCoords)
    (hcross : ∀ m : D → ℤ, M.BalancedN m → τ.pairN m = 0 → S.crossingN (M.flowN m) = 0)
    {u w : M.Vertex} {L₁ L₂ : List D} (h₁ : M.IsVWalk u L₁ w) (h₂ : M.IsVWalk u L₂ w)
    (hc : (L₁.map τ.ω).sum = (L₂.map τ.ω).sum) : S.fsCr L₁ = S.fsCr L₂ := by
  have hlin : ∀ x, M.flowN (fsWch L₁ - fsWch L₂) x = M.flowN (fsWch L₁) x - M.flowN (fsWch L₂) x := by
    intro x; simp only [flowN, Pi.sub_apply]; ring
  have hbal : M.BalancedN (fsWch L₁ - fsWch L₂) := by
    intro v
    rw [Finset.sum_congr rfl fun x _ => hlin x, Finset.sum_sub_distrib, fsWch_bd h₁, fsWch_bd h₂,
      sub_self]
  have hp : τ.pairN (fsWch L₁ - fsWch L₂) = 0 := by
    have : τ.pairN (fsWch L₁ - fsWch L₂) = τ.pairN (fsWch L₁) - τ.pairN (fsWch L₂) := by
      unfold TorusCoords.pairN
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    rw [this, fsPairN_wch, fsPairN_wch, hc, sub_self]
  have h0 := hcross _ hbal hp
  have e : S.crossingN (M.flowN (fsWch L₁ - fsWch L₂)) =
      S.crossingN (M.flowN (fsWch L₁)) - S.crossingN (M.flowN (fsWch L₂)) := by
    rw [fsCrossingN_eq, fsCrossingN_eq, fsCrossingN_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hlin]; ring
  rw [e, fsCrossingN_wch, fsCrossingN_wch] at h0
  linarith
lemma fsMem_sector_iff (i : Fin (n + 1)) (d : D) :
    d ∈ S.sector i ↔ ∃ s, 1 ≤ s ∧ s ≤ S.sectorLen i ∧ (M.σ ^ s) (S.inC i) = d := by
  unfold sector
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j + 1, by omega, by omega, rfl⟩
  · rintro ⟨s, h1, h2, rfl⟩
    exact ⟨s - 1, by omega, by rw [Nat.sub_add_cancel h1]⟩
lemma fsVert_of_mem_sector {i : Fin (n + 1)} {d : D} (h : d ∈ S.sector i) :
    M.vert d = S.vertex i := by
  obtain ⟨s, -, -, rfl⟩ := (S.fsMem_sector_iff i d).1 h
  show M.vert _ = M.vert (S.inC i)
  exact (M.vert_eq_iff _ _).2 (Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.SameCycle.refl _ _))
lemma fsVert_outC (i : Fin (n + 1)) : M.vert (S.outC i) = S.vertex i :=
  ((M.vert_eq_iff _ _).2 (S.same_vertex i)).symm
lemma fsInC_not_mem (i : Fin (n + 1)) : S.inC i ∉ S.sector i := by
  intro h
  obtain ⟨s, hs1, hsL, hs⟩ := (S.fsMem_sector_iff i _).1 h
  have hL := S.pow_sectorLen i
  have e : (M.σ ^ S.sectorLen i) (S.inC i) = (M.σ ^ (S.sectorLen i - s)) (S.inC i) := by
    conv_lhs => rw [show S.sectorLen i = (S.sectorLen i - s) + s by omega, pow_add,
      Perm.mul_apply, hs]
  rw [hL] at e
  by_cases h0 : S.sectorLen i - s = 0
  · rw [h0, pow_zero, Perm.one_apply] at e
    exact S.ne i e.symm
  · exact S.sectorLen_min i (m := S.sectorLen i - s) (by omega) (Nat.pos_of_ne_zero h0) e.symm
lemma fsσ_outC_not_mem (i : Fin (n + 1)) : M.σ (S.outC i) ∉ S.sector i := by
  intro h
  obtain ⟨s, hs1, hsL, hs⟩ := (S.fsMem_sector_iff i _).1 h
  have e : (M.σ ^ (s - 1)) (S.inC i) = S.outC i := by
    apply M.σ.injective
    rw [← hs, ← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hs1]
  by_cases h0 : s - 1 = 0
  · rw [h0, pow_zero, Perm.one_apply] at e
    exact S.ne i e
  · exact S.sectorLen_min i (m := s - 1) (by omega) (Nat.pos_of_ne_zero h0) e
lemma fsMem_sector_σ_iff {i : Fin (n + 1)} {c : D} (h1 : c ≠ S.inC i) (h2 : c ≠ S.outC i) :
    M.σ c ∈ S.sector i ↔ c ∈ S.sector i := by
  constructor
  · intro h
    obtain ⟨s, hs1, hsL, hs⟩ := (S.fsMem_sector_iff i _).1 h
    have e : (M.σ ^ (s - 1)) (S.inC i) = c := by
      apply M.σ.injective
      rw [← hs, ← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hs1]
    have hs0 : s - 1 ≠ 0 := by
      intro h0
      rw [h0, pow_zero, Perm.one_apply] at e
      exact h1 e.symm
    exact (S.fsMem_sector_iff i _).2 ⟨s - 1, by omega, by omega, e⟩
  · intro h
    obtain ⟨s, hs1, hsL, hs⟩ := (S.fsMem_sector_iff i _).1 h
    have hsL' : s ≠ S.sectorLen i := by
      intro hh
      apply h2
      rw [← hs, hh, S.pow_sectorLen]
    refine (S.fsMem_sector_iff i _).2 ⟨s + 1, by omega, by omega, ?_⟩
    rw [pow_succ', Perm.mul_apply, hs]
lemma fsMu_of_vert (hS : S.IsSimple) {i : Fin (n + 1)} {d : D} (hd : M.vert d = S.vertex i) :
    S.fsMu d = if d ∈ S.sector i then 1 else 0 := by
  unfold fsMu
  refine Finset.sum_eq_single i (fun j _ hji => ?_) (by simp)
  rw [if_neg]
  intro hj
  exact hji (hS.1 ((S.fsVert_of_mem_sector hj).symm.trans hd))
lemma fsMu_eq_zero_of_not_mem (hS : S.IsSimple) {i : Fin (n + 1)} {d : D}
    (hd : M.vert d = S.vertex i) (hn : d ∉ S.sector i) : S.fsMu d = 0 := by
  rw [S.fsMu_of_vert hS hd, if_neg hn]
public def fsFwalk (k : Fin (n + 1)) : List D :=
  (List.range (S.segLen k)).map fun t => (M.φ ^ t) (M.σ (S.outC k))
lemma fsFwalk_isVWalk (k : Fin (n + 1)) :
    M.IsVWalk (S.vertex k) (S.fsFwalk k) (S.vertex (k + 1)) := by
  have h := fsIsVWalk_phi (M := M) (M.σ (S.outC k)) (S.segLen k)
  rw [S.pow_segLen k, vert_σ, vert_σ, S.fsVert_outC] at h
  exact h
lemma fsFwalk_cls (τ : M.TorusCoords) (k : Fin (n + 1)) :
    ((S.fsFwalk k).map τ.ω).sum = τ.segDisp S k := by
  unfold fsFwalk TorusCoords.segDisp
  rw [List.map_map, fsLsum_range]
  rfl
lemma fsFace_phi_pow (d : D) : ∀ t : ℕ, M.face ((M.φ ^ t) d) = M.face d
  | 0 => rfl
  | t + 1 => by rw [pow_succ', Perm.mul_apply, face_φ, fsFace_phi_pow d t]
lemma fsFace_sub_one (i : Fin (n + 1)) : M.cornerFace (S.inC i) = S.face (i - 1) := by
  have h := S.same_face (i - 1)
  rw [sub_add_cancel] at h
  exact h.symm
theorem fsCr_fwalk (hS : S.IsSimple) (k : Fin (n + 1)) : S.fsCr (S.fsFwalk k) = 0 := by
  set L := S.segLen k with hLdef
  set e : ℕ → D := fun t => (M.φ ^ t) (M.σ (S.outC k)) with hedef
  have heL : e L = M.σ (S.inC (k + 1)) := S.pow_segLen k
  have he0 : e 0 = M.σ (S.outC k) := by simp [hedef]
  have hsucc : ∀ t, e (t + 1) = M.σ (M.α (e t)) := by
    intro t
    show (M.φ ^ (t + 1)) (M.σ (S.outC k)) = M.σ (M.α ((M.φ ^ t) (M.σ (S.outC k))))
    rw [pow_succ', Perm.mul_apply, φ_apply]
  have hmin0 : ∀ t, t < L → e t ≠ M.σ (S.inC (k + 1)) := by
    intro t ht h
    exact Nat.find_min (S.exists_segLen k) ht h
  have hnoret : ∀ t, 0 < t → t < L → e t ≠ e 0 := by
    intro t ht0 htL h
    have h' : (M.φ ^ t) (M.σ (S.outC k)) = M.σ (S.outC k) := by
      have := h; rw [he0] at this; exact this
    have : e (L - t) = M.σ (S.inC (k + 1)) := by
      rw [← heL]
      show (M.φ ^ (L - t)) (M.σ (S.outC k)) = (M.φ ^ L) (M.σ (S.outC k))
      conv_rhs => rw [show L = (L - t) + t by omega, pow_add, Perm.mul_apply, h']
    exact hmin0 (L - t) (by omega) this
  have hface : ∀ t, M.face (e t) = S.face k := by
    intro t
    show M.face ((M.φ ^ t) (M.σ (S.outC k))) = M.cornerFace (S.outC k)
    rw [fsFace_phi_pow]
    rfl
  have hmid : ∀ t, t + 1 < L → S.fsMu (M.σ (M.α (e t))) = S.fsMu (M.α (e t)) := by
    intro t ht
    unfold fsMu
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc1 : M.α (e t) ≠ S.inC i := by
      intro hc
      have hf : S.face (i - 1) = S.face k := by
        rw [← S.fsFace_sub_one i, ← hc]
        show M.face (M.σ (M.α (e t))) = S.face k
        rw [← hsucc, hface]
      have hi : i = k + 1 := by
        have := hS.2 hf
        rw [← this, sub_add_cancel]
      apply hmin0 (t + 1) ht
      rw [hsucc, hc, hi]
    have hc2 : M.α (e t) ≠ S.outC i := by
      intro hc
      have hf : S.face i = S.face k := by
        show M.cornerFace (S.outC i) = S.face k
        rw [← hc]
        show M.face (M.σ (M.α (e t))) = S.face k
        rw [← hsucc, hface]
      have hi : i = k := hS.2 hf
      apply hnoret (t + 1) (by omega) ht
      rw [hsucc, hc, hi, he0]
    by_cases hm : M.α (e t) ∈ S.sector i
    · rw [if_pos hm, if_pos ((S.fsMem_sector_σ_iff hc1 hc2).2 hm)]
    · rw [if_neg hm, if_neg (fun h' => hm ((S.fsMem_sector_σ_iff hc1 hc2).1 h'))]
  have hstart : S.fsMu (e 0) = 0 := by
    rw [he0]
    exact S.fsMu_eq_zero_of_not_mem hS (by rw [vert_σ, S.fsVert_outC]) (S.fsσ_outC_not_mem k)
  have hend : S.fsMu (S.inC (k + 1)) = 0 :=
    S.fsMu_eq_zero_of_not_mem hS rfl (S.fsInC_not_mem (k + 1))
  have htel : ∑ t ∈ Finset.range L, (S.fsMu (e t) - S.fsMu (e (t + 1))) =
      S.fsMu (e 0) - S.fsMu (e L) :=
    Finset.sum_range_sub' (fun t => S.fsMu (e t)) L
  have hsplit : S.fsCr (S.fsFwalk k) = (S.fsMu (e 0) - S.fsMu (e L)) +
      ∑ t ∈ Finset.range L, (S.fsMu (M.σ (M.α (e t))) - S.fsMu (M.α (e t))) := by
    rw [← htel, ← Finset.sum_add_distrib]
    unfold fsCr fsFwalk
    rw [List.map_map, fsLsum_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    show S.fsMu (e t) - S.fsMu (M.α (e t)) = _
    rw [hsucc t]
    ring
  rw [hsplit]
  rcases Nat.eq_zero_or_pos L with hL0 | hLpos
  · rw [hL0]; simp
  · obtain ⟨L', hL'⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    have hz : ∑ t ∈ Finset.range L', (S.fsMu (M.σ (M.α (e t))) - S.fsMu (M.α (e t))) = 0 :=
      Finset.sum_eq_zero fun t ht => by
        rw [Finset.mem_range] at ht
        rw [hmid t (by omega), sub_self]
    have hlast : M.α (e L') = S.inC (k + 1) := by
      apply M.σ.injective
      rw [← hsucc, ← hL', heL]
    rw [hL', Finset.sum_range_succ, hz, hlast, hstart, ← hL', heL, hend]
    ring
end VFCurve
namespace TorusCoords.TightSetup
variable {τ : M.TorusCoords} (St : τ.TightSetup)
lemma fsNext_pow_succ_val (g : St.Gap) (j : ℕ) :
    ((St.gNext ^ (j + 1)) g).1 =
      (M.rowNext St.A ((St.gNext ^ j) g).1.1, ((St.gNext ^ j) g).1.2 + τ.ω ((St.gNext ^ j) g).1.1) := by
  rw [pow_succ', Perm.mul_apply]
  rfl
public noncomputable def fsRowL (g : St.Gap) (m : ℕ) : List D :=
  ((List.range m).reverse).map fun j => M.α ((St.gNext ^ j) g).1.1
lemma fsRowL_succ (g : St.Gap) (m : ℕ) :
    St.fsRowL g (m + 1) = M.α ((St.gNext ^ m) g).1.1 :: St.fsRowL g m := by
  simp [fsRowL, List.range_succ]
lemma fsRowL_isVWalk (g : St.Gap) : ∀ m : ℕ,
    M.IsVWalk (M.vert ((St.gNext ^ m) g).1.1) (St.fsRowL g m) (M.vert g.1.1)
  | 0 => by simp [fsRowL]
  | m + 1 => by
    rw [fsRowL_succ]
    simp only [isVWalk_cons]
    refine ⟨?_, ?_⟩
    · rw [St.fsNext_pow_succ_val g m]
      exact (St.hA.vert_rowNext ((St.gNext ^ m) g).2).symm
    · have e : M.head (M.α ((St.gNext ^ m) g).1.1) = M.vert ((St.gNext ^ m) g).1.1 := by
        simp [head, M.α_α]
      rw [e]
      exact fsRowL_isVWalk g m
lemma fsRowL_cls (g : St.Gap) : ∀ m : ℕ,
    ((St.fsRowL g m).map τ.ω).sum = g.1.2 - ((St.gNext ^ m) g).1.2
  | 0 => by simp [fsRowL]
  | m + 1 => by
    rw [fsRowL_succ, List.map_cons, List.sum_cons, fsRowL_cls g m, τ.ω_α, St.fsNext_pow_succ_val g m]
    dsimp only
    abel
lemma fsRowL_cr {n : ℕ} (S : M.VFCurve n) (g : St.Gap) : ∀ m : ℕ,
    S.fsCr (St.fsRowL g m) = -∑ j ∈ Finset.range m, S.fsCpt ((St.gNext ^ j) g).1.1
  | 0 => by simp [fsRowL]
  | m + 1 => by
    rw [fsRowL_succ, VFCurve.fsCr_cons, fsRowL_cr S g m, S.fsCpt_α, Finset.sum_range_succ]
    ring
section Lift
variable {n : ℕ} (S : M.VFCurve n)
public def FsTransverse : Prop :=
  ∀ i, (∀ d ∈ St.A, M.vert d = S.vertex i → d ∈ S.sector i) ∧
    (∀ e ∈ St.A, M.head e = S.vertex i → M.α e ∉ S.sector i)
variable {St S}
lemma FsTransverse.mu_α (htr : St.FsTransverse S) {o : D} (ho : o ∈ St.A) : S.fsMu (M.α o) = 0 := by
  unfold VFCurve.fsMu
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [if_neg]
  intro h
  exact (htr i).2 o ho ((S.fsVert_of_mem_sector h)) h
lemma FsTransverse.cpt_eq (htr : St.FsTransverse S) {o : D} (ho : o ∈ St.A) : S.fsCpt o = S.fsMu o := by
  rw [VFCurve.fsCpt, htr.mu_α ho, sub_zero]
lemma FsTransverse.cpt_nonneg (htr : St.FsTransverse S) {o : D} (ho : o ∈ St.A) : 0 ≤ S.fsCpt o := by
  rw [htr.cpt_eq ho]; exact S.fsMu_nonneg o
lemma FsTransverse.one_le_cpt (htr : St.FsTransverse S) {o : D} (ho : o ∈ St.A) {i : Fin (n + 1)}
    (hv : M.vert o = S.vertex i) : 1 ≤ S.fsCpt o := by
  rw [htr.cpt_eq ho]
  unfold VFCurve.fsMu
  have h1 : (if o ∈ S.sector i then (1 : ℤ) else 0) = 1 := if_pos ((htr i).1 o ho hv)
  calc (1 : ℤ) = if o ∈ S.sector i then 1 else 0 := h1.symm
    _ ≤ ∑ j, if o ∈ S.sector j then (1 : ℤ) else 0 :=
      Finset.single_le_sum (f := fun j => if o ∈ S.sector j then (1 : ℤ) else 0)
        (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
lemma FsTransverse.mu_le (htr : St.FsTransverse S) {o d : D} (ho : o ∈ St.A)
    (hd : M.vert d = M.vert o) : S.fsMu d ≤ S.fsMu o := by
  unfold VFCurve.fsMu
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : d ∈ S.sector i
  · have h' := (htr i).1 o ho ((hd.symm.trans (S.fsVert_of_mem_sector h)))
    simp [h, h']
  · rw [if_neg h]; split_ifs <;> norm_num
lemma FsTransverse.sum_cpt_nonneg (htr : St.FsTransverse S) (g : St.Gap) (m : ℕ) :
    0 ≤ ∑ j ∈ Finset.range m, S.fsCpt ((St.gNext ^ j) g).1.1 :=
  Finset.sum_nonneg fun j _ => htr.cpt_nonneg ((St.gNext ^ j) g).2
lemma FsTransverse.cpt_le_sum (htr : St.FsTransverse S) (g : St.Gap) {m : ℕ} (hm : 1 ≤ m) :
    S.fsCpt g.1.1 ≤ ∑ j ∈ Finset.range m, S.fsCpt ((St.gNext ^ j) g).1.1 := by
  have := Finset.single_le_sum (f := fun j => S.fsCpt ((St.gNext ^ j) g).1.1)
    (fun j _ => htr.cpt_nonneg ((St.gNext ^ j) g).2) (Finset.mem_range.2 (show 0 < m by omega))
  simpa using this
variable (St S)
public structure FsLift where
  idx : ℤ → Fin (n + 1)
  pos : ℤ → ℤ × ℤ
  o : ℤ → D
  o_mem : ∀ r, o r ∈ St.A
  o_vert : ∀ r, M.vert (o r) = S.vertex (idx r)
  idx_succ : ∀ r, idx (r + 1) = idx r + 1
  pos_succ : ∀ r, pos (r + 1) = pos r + τ.segDisp S (idx r)
  row : ∀ r, St.lev (o r) (pos r) = r
variable {St S}
namespace FsLift
variable (Λ : St.FsLift S)
public def sep (r : ℤ) : St.Gap := ⟨(Λ.o r, Λ.pos r), Λ.o_mem r⟩
lemma sep_row (r : ℤ) : St.gRow (Λ.sep r) = r := Λ.row r
public def Right (g : St.Gap) : Prop := ∃ m : ℕ, (St.gNext ^ m) (Λ.sep (St.gRow g)) = g
lemma exists_link (hS : S.IsSimple) {r r' : ℤ} (h1 : r' ≤ r + 1) (h2 : r ≤ r' + 1) :
    ∃ Lw : List D, M.IsVWalk (S.vertex (Λ.idx r)) Lw (S.vertex (Λ.idx r')) ∧
      (Lw.map τ.ω).sum = Λ.pos r' - Λ.pos r ∧ S.fsCr Lw = 0 := by
  rcases (show r' = r + 1 ∨ r' = r ∨ r' = r - 1 by omega) with h | h | h
  · subst h
    refine ⟨S.fsFwalk (Λ.idx r), ?_, ?_, S.fsCr_fwalk hS _⟩
    · rw [Λ.idx_succ]; exact S.fsFwalk_isVWalk _
    · rw [S.fsFwalk_cls τ, Λ.pos_succ]; abel
  · subst h
    exact ⟨[], by simp, by simp, rfl⟩
  · subst h
    have hi : Λ.idx r = Λ.idx (r - 1) + 1 := by
      have := Λ.idx_succ (r - 1); rwa [sub_add_cancel] at this
    have hp : Λ.pos r = Λ.pos (r - 1) + τ.segDisp S (Λ.idx (r - 1)) := by
      have := Λ.pos_succ (r - 1); rwa [sub_add_cancel] at this
    refine ⟨(S.fsFwalk (Λ.idx (r - 1))).reverse.map M.α, ?_, ?_, ?_⟩
    · rw [hi]; exact (S.fsFwalk_isVWalk _).reverse
    · rw [fsSum_rev_α _ τ.ω τ.ω_α, S.fsFwalk_cls τ, hp]; abel
    · rw [S.fsCr_reverse, S.fsCr_fwalk hS]; simp
theorem right_closed (hS : S.IsSimple) (htr : St.FsTransverse S)
    (hcross : ∀ m : D → ℤ, M.BalancedN m → τ.pairN m = 0 → S.crossingN (M.flowN m) = 0)
    {g h : St.Gap} (hg : Λ.Right g) (hgh : St.gArc g h) : Λ.Right h := by
  obtain ⟨m, hm⟩ := hg
  set r := St.gRow g with hr
  have hrows := St.gArc_row hgh
  obtain ⟨x, hx, hsrc, htgt, hpos⟩ := hgh
  rcases hx with ⟨v, rfl⟩ | ⟨e, rfl⟩
  ·
    dsimp only at hsrc htgt hpos
    obtain ⟨hgA, h1⟩ := vIn_spec hsrc
    obtain ⟨hhA, h2⟩ := vOut_spec htgt
    have he : h.1.1 = M.rowNext St.A g.1.1 := St.hA.eq_rowNext hgA hhA (h2.trans h1.symm)
    have hz : h.1.2 = g.1.2 + τ.ω g.1.1 := by
      rw [hpos]; simp only [arcCls, hsrc, nodeVolt, labVolt, add_zero]
    have hh : h = St.gNext g := Subtype.ext (Prod.ext he hz)
    refine ⟨m + 1, ?_⟩
    rw [hh, St.gRow_next, ← hr, pow_succ', Perm.mul_apply, hm]
  · dsimp only at hsrc htgt hpos
    obtain ⟨hgA, h1⟩ := vIn_spec hsrc
    obtain ⟨hhA, h2⟩ := vOut_spec htgt
    have hz : h.1.2 = g.1.2 + τ.ω g.1.1 + τ.ω e := by
      rw [hpos]; simp only [arcCls, hsrc, nodeVolt, labVolt, add_assoc]
    by_contra hcon
    set r' := St.gRow h with hr'
    obtain ⟨k, hk⟩ := St.gSame_row (Λ.sep r') h (by rw [Λ.sep_row])
    have hkneg : k < 0 := by
      by_contra hk0
      apply hcon
      refine ⟨k.toNat, ?_⟩
      show (St.gNext ^ k.toNat) (Λ.sep r') = h
      rw [← hk, ← zpow_natCast, Int.toNat_of_nonneg (show (0 : ℤ) ≤ k by omega)]
    set m' := (-k).toNat with hm'def
    have hm'1 : 1 ≤ m' := by omega
    have hm' : (St.gNext ^ m') h = Λ.sep r' := by
      rw [← hk, ← Perm.mul_apply, ← zpow_natCast, ← zpow_add, hm'def,
        Int.toNat_of_nonneg (show (0 : ℤ) ≤ -k by omega), neg_add_cancel, zpow_zero, Perm.one_apply]
    have hP : M.IsVWalk (M.vert g.1.1) [g.1.1, e] (M.vert h.1.1) := ⟨rfl, h1.symm, h2.symm⟩
    obtain ⟨Lw, hLw, hLwc, hLwcr⟩ := Λ.exists_link hS hrows.1 hrows.2
    have hA1 := St.fsRowL_isVWalk (Λ.sep r) m
    rw [hm] at hA1
    have hA2 := St.fsRowL_isVWalk h m'
    rw [hm'] at hA2
    have hv1 : M.vert (Λ.sep r).1.1 = S.vertex (Λ.idx r) := Λ.o_vert r
    have hv2 : M.vert (Λ.sep r').1.1 = S.vertex (Λ.idx r') := Λ.o_vert r'
    rw [hv1] at hA1
    rw [hv2] at hA2
    have hP' : M.IsVWalk (M.vert g.1.1) (St.fsRowL (Λ.sep r) m ++ Lw ++ St.fsRowL h m')
        (M.vert h.1.1) := (hA1.append hLw).append hA2
    have hcls : ([g.1.1, e].map τ.ω).sum =
        ((St.fsRowL (Λ.sep r) m ++ Lw ++ St.fsRowL h m').map τ.ω).sum := by
      rw [List.map_append, List.map_append, List.sum_append, List.sum_append, St.fsRowL_cls,
        St.fsRowL_cls, hm, hm', hLwc]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hs1 : (Λ.sep r).1.2 = Λ.pos r := rfl
      have hs2 : (Λ.sep r').1.2 = Λ.pos r' := rfl
      rw [hs1, hs2, hz]
      abel
    have heq := S.fsCr_eq_of_walks τ hcross hP hP' hcls
    rw [VFCurve.fsCr_cons, VFCurve.fsCr_cons, VFCurve.fsCr_nil, VFCurve.fsCr_append,
      VFCurve.fsCr_append, St.fsRowL_cr, St.fsRowL_cr, hLwcr] at heq
    have hge : 1 ≤ S.fsCpt g.1.1 +
        ∑ j ∈ Finset.range m, S.fsCpt ((St.gNext ^ j) (Λ.sep r)).1.1 := by
      have h4 : 1 ≤ S.fsCpt (Λ.sep r).1.1 := htr.one_le_cpt (Λ.o_mem r) (Λ.o_vert r)
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0
        have hg0 : g = Λ.sep r := by rw [← hm, pow_zero, Perm.one_apply]
        rw [hg0]
        simp only [Finset.range_zero, Finset.sum_empty, add_zero]
        exact h4
      · have h3 := htr.cpt_le_sum (Λ.sep r) (m := m) h0
        have h5 := htr.cpt_nonneg hgA
        linarith
    have he1 : -S.fsCpt h.1.1 ≤ S.fsCpt e := by
      rw [htr.cpt_eq hhA, VFCurve.fsCpt]
      have h6 := htr.mu_le hhA (d := M.α e) (by rw [h2]; rfl)
      have h7 := S.fsMu_nonneg e
      linarith
    have he2 := htr.cpt_le_sum h (m := m') hm'1
    linarith
end FsLift
end Lift
end TorusCoords.TightSetup
end GNW.CMap
end

-- === MOD 191: GNW.TorusFiveShortSep ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords.TightSetup
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
lemma fs_sIdx_succ (n : ℕ) (r : ℤ) : sIdx n (r + 1) = sIdx n r + 1 := by
  apply Fin.ext
  have h0 := sIdx_val n r
  have h1 := sIdx_val n (r + 1)
  rw [Fin.val_add_one]
  split_ifs with h
  · have hv : ((sIdx n r : ℕ) : ℤ) = n := by rw [h, Fin.val_last]
    have e : (r + 1) % ((n : ℤ) + 1) = 0 := by
      rw [← Int.emod_add_emod, ← h0, hv]
      exact Int.emod_self
    omega
  · have hlt : (sIdx n r : ℕ) < n := by
      have h2 := (sIdx n r).isLt
      have h3 : (sIdx n r : ℕ) ≠ n := fun h' => h (Fin.ext (by rw [h', Fin.val_last]))
      omega
    have e : (r + 1) % ((n : ℤ) + 1) = r % ((n : ℤ) + 1) + 1 := by
      rw [← Int.emod_add_emod, Int.emod_eq_of_lt (by omega) (by omega)]
    omega
lemma fs_sIdx_decomp (n : ℕ) (r : ℤ) :
    r = ((sIdx n r : ℕ) : ℤ) + (r / ((n : ℤ) + 1)) * ((n : ℤ) + 1) := by
  rw [sIdx_val]
  have := Int.emod_add_mul_ediv r ((n : ℤ) + 1)
  linarith [mul_comm ((n : ℤ) + 1) (r / ((n : ℤ) + 1))]
private lemma fs_det_smul_left (x y : ℤ × ℤ) (t : ℤ) : det (t • x) y = t * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
private lemma fs_det_smul_right (x y : ℤ × ℤ) (t : ℤ) : det x (t • y) = t * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
theorem fs_exists_curve_lift (U : τ.TightSetup) :
    ∃ n, ∃ S : M.VFCurve n, ∃ Λ : U.FsLift S, τ.curveCls S = U.Y ∧
      ((n + 1 : ℕ) : ℤ) = det (τ.cls U.A) U.Y ∧ (∀ r, U.IsX (Λ.o r) (Λ.pos r)) ∧
      (∀ r, Λ.idx r = sIdx n r) ∧ (∀ r, U.H (S.outC (Λ.idx r), Λ.pos r) = r + 1) := by
  have hX : ∀ v : ℤ, ∃ q : D × ℤ × ℤ, U.IsX q.1 q.2 ∧ U.lev q.1 q.2 = v :=
    fun v => (U.existsUnique_X v).exists
  choose q hqX hqL using hX
  set N : ℤ := det (τ.cls U.A) U.Y with hNdef
  have hper : ∀ s t : ℤ, q (s + t * N) = ((q s).1, (q s).2 + t • U.Y) := by
    intro s t
    refine (U.existsUnique_X (s + t * N)).unique ⟨hqX _, hqL _⟩ ⟨?_, ?_⟩
    · obtain ⟨hoA, hlo, hhi⟩ := hqX s
      refine ⟨hoA, ?_, ?_⟩
      · show U.lo ((q s).1, (q s).2 + t • U.Y) ≤ 0
        rw [U.lo_shift, fs_det_smul_left, det_self, mul_zero, add_zero]; exact hlo
      · show 0 < U.hi ((q s).1, (q s).2 + t • U.Y)
        rw [U.hi_shift, fs_det_smul_left, det_self, mul_zero, add_zero]; exact hhi
    · show U.lev (q s).1 ((q s).2 + t • U.Y) = s + t * N
      rw [U.lev_shift, fs_det_smul_right, hqL s, hNdef]
  choose c c' hcv hcH hc'v hc'H hface hcG using
    fun s : ℤ => U.exists_strip (hqX s) (hqL s) (hqX (s + 1)) (hqL (s + 1))
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le U.hN.le
  have hm1 : 1 ≤ m := by have := U.hN; omega
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hNn : N = (n : ℤ) + 1 := by rw [hNdef, hm]; push_cast; ring
  have hqN : q ((n : ℤ) + 1) = ((q 0).1, (q 0).2 + U.Y) := by
    have e := hper 0 1
    rw [one_mul, zero_add, one_smul, hNn] at e
    exact e
  have hin : ∀ i : Fin (n + 1),
      M.vert (c' (((i - 1 : Fin (n + 1)) : ℕ) : ℤ)) = M.vert (q ((i : ℕ) : ℤ)).1 ∧
      U.H (c' (((i - 1 : Fin (n + 1)) : ℕ) : ℤ), (q ((i : ℕ) : ℤ)).2) = ((i : ℕ) : ℤ) := by
    intro i
    rw [Fin.coe_sub_one]
    split_ifs with h0
    · subst h0
      have h3 := hc'v (n : ℤ)
      have h4 := hc'H (n : ℤ)
      rw [hqN] at h3 h4
      dsimp only at h3 h4
      rw [U.H_shift] at h4
      simp only [Fin.val_zero, Nat.cast_zero]
      refine ⟨h3, ?_⟩
      rw [← hNdef, hNn] at h4
      omega
    · have hi : (i : ℕ) ≠ 0 := fun h => h0 (Fin.ext h)
      have e : (((i : ℕ) - 1 : ℕ) : ℤ) + 1 = ((i : ℕ) : ℤ) := by omega
      have h3 := hc'v (((i : ℕ) - 1 : ℕ) : ℤ)
      have h4 := hc'H (((i : ℕ) - 1 : ℕ) : ℤ)
      rw [e] at h3 h4
      exact ⟨h3, h4⟩
  have hterm : ∀ s : ℤ, U.G (M.σ (c' s)) - U.G (M.σ (c s)) = (q (s + 1)).2 - (q s).2 := by
    intro s
    have e := hcG s
    calc U.G (M.σ (c' s)) - U.G (M.σ (c s))
        = ((q s).2 - U.G (M.σ (c s))) - ((q s).2 - U.G (M.σ (c' s))) := by abel
      _ = ((q (s + 1)).2 - U.G (M.σ (c' s))) - ((q s).2 - U.G (M.σ (c' s))) := by rw [e]
      _ = (q (s + 1)).2 - (q s).2 := by abel
  let S : M.VFCurve n :=
    { inC := fun i => c' (((i - 1 : Fin (n + 1)) : ℕ) : ℤ)
      outC := fun i => c ((i : ℕ) : ℤ)
      same_vertex := fun i => (M.vert_eq_iff _ _).1 ((hin i).1.trans (hcv _).symm)
      ne := fun i h => by
        have h' : c' (((i - 1 : Fin (n + 1)) : ℕ) : ℤ) = c ((i : ℕ) : ℤ) := h
        have h1 := (hin i).2
        have h2 := hcH ((i : ℕ) : ℤ)
        rw [h'] at h1
        omega
      same_face := fun i => by
        show M.face (M.σ (c ((i : ℕ) : ℤ))) =
          M.face (M.σ (c' (((i + 1 - 1 : Fin (n + 1)) : ℕ) : ℤ)))
        rw [add_sub_cancel_right]
        exact hface _ }
  have hseg : ∀ i : Fin (n + 1),
      τ.segDisp S i = (q (((i : ℕ) : ℤ) + 1)).2 - (q ((i : ℕ) : ℤ)).2 := by
    intro i
    have e1 : τ.segDisp S i = U.G (M.σ (S.inC (i + 1))) - U.G (M.σ (S.outC i)) := by
      unfold TorusCoords.segDisp
      rw [← S.pow_segLen i, potential_pow U.hG]
      abel
    rw [e1]
    show U.G (M.σ (c' (((i + 1 - 1 : Fin (n + 1)) : ℕ) : ℤ))) - U.G (M.σ (c ((i : ℕ) : ℤ))) = _
    rw [add_sub_cancel_right]
    exact hterm _
  have hsum : ∑ i : Fin (n + 1), ((q (((i : ℕ) : ℤ) + 1)).2 - (q ((i : ℕ) : ℤ)).2) =
      (q ((n : ℤ) + 1)).2 - (q 0).2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (q ((k : ℤ) + 1)).2 - (q (k : ℤ)).2) (n + 1)]
    have h2 := Finset.sum_range_sub (fun k : ℕ => (q (k : ℤ)).2) (n + 1)
    push_cast at h2
    exact h2
  have hdec : ∀ r : ℤ, q r = ((q ((sIdx n r : ℕ) : ℤ)).1,
      (q ((sIdx n r : ℕ) : ℤ)).2 + (r / ((n : ℤ) + 1)) • U.Y) := by
    intro r
    have e := hper ((sIdx n r : ℕ) : ℤ) (r / ((n : ℤ) + 1))
    rw [hNn, ← fs_sIdx_decomp] at e
    exact e
  have hdec1 : ∀ r : ℤ, q (r + 1) = ((q (((sIdx n r : ℕ) : ℤ) + 1)).1,
      (q (((sIdx n r : ℕ) : ℤ) + 1)).2 + (r / ((n : ℤ) + 1)) • U.Y) := by
    intro r
    have e := hper (((sIdx n r : ℕ) : ℤ) + 1) (r / ((n : ℤ) + 1))
    have e2 : ((sIdx n r : ℕ) : ℤ) + 1 + r / ((n : ℤ) + 1) * N = r + 1 := by
      rw [hNn]; have := fs_sIdx_decomp n r; linarith
    rw [e2] at e
    exact e
  let Λ : U.FsLift S :=
    { idx := sIdx n
      pos := fun r => (q r).2
      o := fun r => (q r).1
      o_mem := fun r => (hqX r).1
      o_vert := fun r => by
        show M.vert (q r).1 = M.vert (c' (((sIdx n r - 1 : Fin (n + 1)) : ℕ) : ℤ))
        rw [(hin (sIdx n r)).1, hdec r]
      idx_succ := fs_sIdx_succ n
      pos_succ := fun r => by
        show (q (r + 1)).2 = (q r).2 + τ.segDisp S (sIdx n r)
        rw [hseg, hdec1 r, hdec r]
        dsimp only
        abel
      row := hqL }
  refine ⟨n, S, Λ, ?_, hm.symm, fun r => hqX r, fun r => rfl, fun r => ?_⟩
  swap
  · show U.H (c (((sIdx n r : ℕ) : ℤ)), (q r).2) = r + 1
    rw [hdec r, U.H_shift, hcH, fs_det_smul_right, ← hNdef, hNn]
    have := fs_sIdx_decomp n r
    linarith
  rw [τ.curveCls_eq_sumG S U.hG]
  calc ∑ i : Fin (n + 1), (U.G (M.σ (S.inC (i + 1))) - U.G (M.σ (S.outC i)))
      = ∑ i : Fin (n + 1), ((q (((i : ℕ) : ℤ) + 1)).2 - (q ((i : ℕ) : ℤ)).2) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        show U.G (M.σ (c' (((i + 1 - 1 : Fin (n + 1)) : ℕ) : ℤ))) - U.G (M.σ (c ((i : ℕ) : ℤ))) = _
        rw [add_sub_cancel_right]
        exact hterm _
    _ = (q ((n : ℤ) + 1)).2 - (q 0).2 := hsum
    _ = U.Y := by rw [hqN]; exact add_sub_cancel_left _ _
public structure FsSep (St : τ.TightSetup) (T : ℤ × ℤ) (R : Set St.Gap) : Prop where
  closed : ∀ g h, g ∈ R → St.gArc g h → h ∈ R
  periodic : ∀ g, g ∈ R ↔ St.gAdd g St.Y ∈ R
  shiftT : ∀ g, g ∈ R → St.gAdd g T ∈ R
  strictT : ∀ g, ∃ k : ℤ, (St.gNext ^ k) g ∈ R ∧ St.gAdd ((St.gNext ^ k) g) (-T) ∉ R
  row_in : ∀ g, ∃ k : ℤ, (St.gNext ^ k) g ∈ R
  row_out : ∀ g, ∃ k : ℤ, (St.gNext ^ k) g ∉ R
lemma fs_basis {T Y : ℤ × ℤ} (hT : det T Y = 1) (w : ℤ × ℤ) :
    w = det w Y • T + det T w • Y := by
  simp only [det] at hT ⊢
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    linear_combination (-w.1) * hT
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    linear_combination (-w.2) * hT
lemma fs_primitive {T Y : ℤ × ℤ} (hT : det T Y = 1) : Lattice.Primitive Y := by
  unfold Lattice.Primitive
  rw [← Int.isCoprime_iff_gcd_eq_one]
  refine ⟨-T.2, T.1, ?_⟩
  simp only [det] at hT
  linear_combination hT
variable {St : τ.TightSetup} {T : ℤ × ℤ} {R : Set St.Gap}
public def fsJ (St : τ.TightSetup) (T : ℤ × ℤ) (R : Set St.Gap) (g : St.Gap) : Set ℤ :=
  {j | St.gAdd g (-(j • T)) ∈ R}
public noncomputable def fsF (St : τ.TightSetup) (T : ℤ × ℤ) (R : Set St.Gap) (g : St.Gap) : ℤ :=
  sSup (fsJ St T R g) + 1
lemma fs_next_period (g : St.Gap) (c : ℕ) :
    (St.gNext ^ (c * minimalPeriod (M.rowNext St.A) g.1.1)) g = St.gAdd g ((c : ℤ) • St.p) := by
  apply Subtype.ext
  rw [St.gNext_pow_val]
  exact St.rowsPf_nx_period_mul g.2 c g.1.2
lemma fs_add_neg_period (g : St.Gap) (c : ℕ) :
    St.gAdd g (-((c : ℤ) • St.p)) =
      (St.gNext ^ (-((c * minimalPeriod (M.rowNext St.A) g.1.1 : ℕ) : ℤ))) g := by
  set x := St.gAdd g (-((c : ℤ) • St.p)) with hx
  have h : (St.gNext ^ (c * minimalPeriod (M.rowNext St.A) g.1.1)) x = g := by
    have h1 := fs_next_period x c
    have e : x.1.1 = g.1.1 := rfl
    rw [e] at h1
    rw [h1, hx, St.gAdd_add, neg_add_cancel, St.gAdd_zero]
  apply (St.gNext ^ (c * minimalPeriod (M.rowNext St.A) g.1.1)).injective
  rw [h, ← Perm.mul_apply, ← zpow_natCast, ← zpow_add, add_neg_cancel, zpow_zero, Perm.one_apply]
namespace FsSep
variable (hR : St.FsSep T R)
include hR
lemma next_mem {g : St.Gap} (hg : g ∈ R) : St.gNext g ∈ R := hR.closed _ _ hg (St.gArc_next g)
lemma pow_mem {g : St.Gap} (hg : g ∈ R) : ∀ n : ℕ, (St.gNext ^ n) g ∈ R
  | 0 => by rw [pow_zero, Perm.one_apply]; exact hg
  | n + 1 => by rw [pow_succ', Perm.mul_apply]; exact hR.next_mem (pow_mem hg n)
lemma zpow_mono {g : St.Gap} {k k' : ℤ} (hk : (St.gNext ^ k) g ∈ R) (hkk : k ≤ k') :
    (St.gNext ^ k') g ∈ R := by
  have e : (St.gNext ^ k') g = (St.gNext ^ (k' - k).toNat) ((St.gNext ^ k) g) := by
    rw [← Perm.mul_apply, ← zpow_natCast, ← zpow_add,
      Int.toNat_of_nonneg (show (0 : ℤ) ≤ k' - k by omega), sub_add_cancel]
  rw [e]
  exact hR.pow_mem hk _
lemma mem_add_Y (g : St.Gap) (c : ℤ) : St.gAdd g (c • St.Y) ∈ R ↔ g ∈ R := by
  induction c using Int.induction_on with
  | zero => rw [zero_smul, St.gAdd_zero]
  | succ c ih =>
    rw [add_smul, one_smul, ← St.gAdd_add, ← hR.periodic]
    exact ih
  | pred c ih =>
    rw [hR.periodic, St.gAdd_add,
      show (-(c : ℤ) - 1) • St.Y + St.Y = -(c : ℤ) • St.Y by rw [sub_smul, one_smul, sub_add_cancel]]
    exact ih
lemma mem_add_T {g : St.Gap} (hg : g ∈ R) : ∀ n : ℕ, St.gAdd g ((n : ℤ) • T) ∈ R
  | 0 => by rw [Nat.cast_zero, zero_smul, St.gAdd_zero]; exact hg
  | n + 1 => by
    rw [Nat.cast_succ, add_smul, one_smul, ← St.gAdd_add]
    exact hR.shiftT _ (mem_add_T hg n)
lemma J_down {g : St.Gap} {i j : ℤ} (hj : j ∈ fsJ St T R g) (hij : i ≤ j) : i ∈ fsJ St T R g := by
  have h := hR.mem_add_T hj (j - i).toNat
  rw [St.gAdd_add, Int.toNat_of_nonneg (show (0 : ℤ) ≤ j - i by omega)] at h
  show St.gAdd g (-(i • T)) ∈ R
  have e : -(j • T) + (j - i) • T = -(i • T) := by rw [sub_smul]; abel
  rw [← e]
  exact h
lemma NT_eq (hT : det T St.Y = 1) :
    det (τ.cls St.A) St.Y • T = (St.rowsPf_k : ℤ) • St.p + det (τ.cls St.A) T • St.Y := by
  have h := fs_basis hT (τ.cls St.A)
  have hk : τ.cls St.A = (St.rowsPf_k : ℤ) • St.p := by rw [St.rowsPf_cls, natCast_zsmul]
  have e : det T (τ.cls St.A) = -det (τ.cls St.A) T := by simp only [det]; ring
  rw [e, neg_smul] at h
  rw [← hk]
  nth_rewrite 2 [h]
  abel
lemma mem_add_cN (hT : det T St.Y = 1) (g : St.Gap) (c : ℤ) :
    St.gAdd g ((c * det (τ.cls St.A) St.Y) • T) ∈ R ↔
      St.gAdd g ((c * St.rowsPf_k) • St.p) ∈ R := by
  have e : (c * det (τ.cls St.A) St.Y) • T =
      (c * St.rowsPf_k) • St.p + (c * det (τ.cls St.A) T) • St.Y := by
    rw [mul_smul, hR.NT_eq hT, smul_add, mul_smul, mul_smul]
  rw [e, ← St.gAdd_add, hR.mem_add_Y]
lemma J_nonempty (hT : det T St.Y = 1) (g : St.Gap) : (fsJ St T R g).Nonempty := by
  obtain ⟨k₀, hk₀⟩ := hR.row_in g
  set L := minimalPeriod (M.rowNext St.A) g.1.1 with hL
  have hLpos : 0 < L := St.rowsPf_L_pos g.2
  have hkpos := St.rowsPf_k_pos
  set c : ℕ := k₀.toNat with hc
  have h1 : (St.gNext ^ (((c * St.rowsPf_k) * L : ℕ) : ℤ)) g ∈ R := by
    refine hR.zpow_mono hk₀ ?_
    have : (k₀ : ℤ) ≤ c := by omega
    have h2 : (c : ℤ) ≤ ((c * St.rowsPf_k * L : ℕ) : ℤ) := by
      push_cast
      have : (1 : ℤ) ≤ St.rowsPf_k * L := by
        have : (1 : ℤ) ≤ L := by exact_mod_cast hLpos
        nlinarith
      nlinarith
    omega
  rw [zpow_natCast, fs_next_period] at h1
  refine ⟨-((c : ℤ) * det (τ.cls St.A) St.Y), ?_⟩
  show St.gAdd g (-(-((c : ℤ) * det (τ.cls St.A) St.Y) • T)) ∈ R
  rw [neg_smul, neg_neg, hR.mem_add_cN hT]
  push_cast at h1
  exact h1
lemma J_bdd (hT : det T St.Y = 1) (g : St.Gap) : BddAbove (fsJ St T R g) := by
  obtain ⟨k₁, hk₁⟩ := hR.row_out g
  set L := minimalPeriod (M.rowNext St.A) g.1.1 with hL
  have hLpos : 0 < L := St.rowsPf_L_pos g.2
  have hkpos := St.rowsPf_k_pos
  set c : ℕ := (-k₁).toNat with hc
  refine ⟨(c : ℤ) * det (τ.cls St.A) St.Y, fun j hj => ?_⟩
  by_contra hlt
  push_neg at hlt
  have h1 := hR.J_down hj hlt.le
  have h2 : St.gAdd g (-(((c * St.rowsPf_k : ℕ) : ℤ) • St.p)) ∈ R := by
    have h3 : St.gAdd g ((-(c : ℤ) * det (τ.cls St.A) St.Y) • T) ∈ R := by
      have : (-(c : ℤ) * det (τ.cls St.A) St.Y) • T =
          -(((c : ℤ) * det (τ.cls St.A) St.Y) • T) := by rw [neg_mul, neg_smul]
      rw [this]; exact h1
    rw [hR.mem_add_cN hT] at h3
    have : (-(c : ℤ) * St.rowsPf_k) • St.p = -(((c * St.rowsPf_k : ℕ) : ℤ) • St.p) := by
      push_cast; rw [neg_mul, neg_smul]
    rw [this] at h3
    exact h3
  rw [fs_add_neg_period] at h2
  apply hk₁
  refine hR.zpow_mono h2 ?_
  have : (-k₁ : ℤ) ≤ c := by omega
  have h4 : (c : ℤ) ≤ ((c * St.rowsPf_k * L : ℕ) : ℤ) := by
    push_cast
    have : (1 : ℤ) ≤ St.rowsPf_k * L := by
      have : (1 : ℤ) ≤ L := by exact_mod_cast hLpos
      nlinarith
    nlinarith
  rw [← hL]
  omega
lemma sSup_mem (hT : det T St.Y = 1) (g : St.Gap) : sSup (fsJ St T R g) ∈ fsJ St T R g :=
  Int.csSup_mem (hR.J_nonempty hT g) (hR.J_bdd hT g)
lemma le_sSup (hT : det T St.Y = 1) {g : St.Gap} {j : ℤ} (hj : j ∈ fsJ St T R g) :
    j ≤ sSup (fsJ St T R g) :=
  le_csSup (hR.J_bdd hT g) hj
lemma fsF_pos_iff (hT : det T St.Y = 1) (g : St.Gap) : 0 < fsF St T R g ↔ g ∈ R := by
  unfold fsF
  constructor
  · intro h
    have h0 := hR.J_down (hR.sSup_mem hT g) (show (0 : ℤ) ≤ sSup (fsJ St T R g) by omega)
    simpa [fsJ, St.gAdd_zero] using h0
  · intro hg
    have h0 : (0 : ℤ) ∈ fsJ St T R g := by simpa [fsJ, St.gAdd_zero] using hg
    have := hR.le_sSup hT h0
    omega
lemma J_add (hT : det T St.Y = 1) (g : St.Gap) (w : ℤ × ℤ) (j : ℤ) :
    j ∈ fsJ St T R (St.gAdd g w) ↔ j - det w St.Y ∈ fsJ St T R g := by
  show St.gAdd (St.gAdd g w) (-(j • T)) ∈ R ↔ St.gAdd g (-((j - det w St.Y) • T)) ∈ R
  have e : w + -(j • T) = -((j - det w St.Y) • T) + det T w • St.Y := by
    conv_lhs => rw [fs_basis hT w]
    rw [sub_smul]
    abel
  rw [St.gAdd_add, e, ← St.gAdd_add, hR.mem_add_Y]
lemma fsF_add (hT : det T St.Y = 1) (g : St.Gap) (w : ℤ × ℤ) :
    fsF St T R (St.gAdd g w) = fsF St T R g + det w St.Y := by
  unfold fsF
  have h1 := hR.sSup_mem hT (St.gAdd g w)
  have h2 := hR.sSup_mem hT g
  have a := hR.le_sSup hT ((hR.J_add hT g w _).1 h1)
  have b := hR.le_sSup hT (g := St.gAdd g w) (j := sSup (fsJ St T R g) + det w St.Y)
    ((hR.J_add hT g w _).2 (by rw [add_sub_cancel_right]; exact h2))
  omega
lemma fsF_mono (hT : det T St.Y = 1) {g h : St.Gap} (hgh : St.gArc g h) :
    fsF St T R g ≤ fsF St T R h := by
  unfold fsF
  have : fsJ St T R g ⊆ fsJ St T R h := fun j hj =>
    hR.closed _ _ hj (St.gArc_add g h _ hgh)
  have := csSup_le_csSup (hR.J_bdd hT h) (hR.J_nonempty hT g) this
  omega
end FsSep
public noncomputable def fsP (St : τ.TightSetup) (T : ℤ × ℤ) (R : Set St.Gap) : M.Node → ℤ
  | Sum.inl o => if ho : o ∈ St.A then fsF St T R ⟨(o, 0), ho⟩ else 0
  | Sum.inr _ => 0
lemma fsP_inl {o : D} (ho : o ∈ St.A) : fsP St T R (Sum.inl o) = fsF St T R ⟨(o, 0), ho⟩ := by
  simp [fsP, ho]
lemma fsP_spec (hspan : ∀ v : M.Vertex, ∃ d ∈ St.A, M.vert d = v) (hR : St.FsSep T R)
    (hT : det T St.Y = 1) (x : M.Arc) (hx : M.IsArc St.A x) :
    fsP St T R x.src ≤ fsP St T R x.tgt + det (M.arcCls τ.ω x) St.Y := by
  obtain ⟨d, hd, hs⟩ := St.isArc_src hspan hx
  obtain ⟨d', hd', ht⟩ := St.isArc_tgt hspan hx
  rw [hs, ht, fsP_inl hd, fsP_inl hd']
  have harc : St.gArc ⟨(d, 0), hd⟩ ⟨(d', 0 + M.arcCls τ.ω x), hd'⟩ := ⟨x, hx, hs, ht, rfl⟩
  have h1 := hR.fsF_mono hT harc
  have h2 := hR.fsF_add hT ⟨(d', 0), hd'⟩ (M.arcCls τ.ω x)
  have e : St.gAdd ⟨(d', 0), hd'⟩ (M.arcCls τ.ω x) = ⟨(d', 0 + M.arcCls τ.ω x), hd'⟩ := rfl
  rw [e] at h2
  omega
public noncomputable def fsSepSetup (hspan : ∀ v : M.Vertex, ∃ d ∈ St.A, M.vert d = v)
    (hR : St.FsSep T R) (hT : det T St.Y = 1) : τ.TightSetup :=
  { St with P := fsP St T R, hP := fsP_spec hspan hR hT }
section SepSetup
variable (hspan : ∀ v : M.Vertex, ∃ d ∈ St.A, M.vert d = v) (hR : St.FsSep T R)
  (hT : det T St.Y = 1)
lemma fsSepSetup_hi {o : D} (ho : o ∈ St.A) (z : ℤ × ℤ) :
    (fsSepSetup hspan hR hT).hi (o, z) = fsF St T R ⟨(o, z), ho⟩ := by
  rw [(fsSepSetup hspan hR hT).hi_of_mem ho]
  show fsP St T R (Sum.inl o) + det z St.Y = _
  rw [fsP_inl ho, ← hR.fsF_add hT]
  show fsF St T R ⟨(o, 0 + z), ho⟩ = _
  rw [zero_add]
lemma fsSepSetup_lo {o : D} (ho : o ∈ St.A) (z : ℤ × ℤ) :
    (fsSepSetup hspan hR hT).lo (o, z) = fsF St T R (St.gNext.symm ⟨(o, z), ho⟩) := by
  rw [(fsSepSetup hspan hR hT).lo_of_mem ho]
  have hp : M.rowPrev St.A o ∈ St.A := St.hA.rowPrev_mem ho
  show fsP St T R (Sum.inl (M.rowPrev St.A o)) + det (z - τ.ω (M.rowPrev St.A o)) St.Y = _
  rw [fsP_inl hp, ← hR.fsF_add hT]
  show fsF St T R ⟨(M.rowPrev St.A o, 0 + (z - τ.ω (M.rowPrev St.A o))), hp⟩ = _
  rw [zero_add]
  rfl
lemma fsSepSetup_isX {o : D} {z : ℤ × ℤ} (hx : (fsSepSetup hspan hR hT).IsX o z) :
    ∃ ho : o ∈ St.A, (⟨(o, z), ho⟩ : St.Gap) ∈ R ∧ St.gNext.symm ⟨(o, z), ho⟩ ∉ R := by
  obtain ⟨ho, hlo, hhi⟩ := hx
  refine ⟨ho, ?_, ?_⟩
  · rw [← hR.fsF_pos_iff hT, ← fsSepSetup_hi hspan hR hT ho]; exact hhi
  · rw [← hR.fsF_pos_iff hT, ← fsSepSetup_lo hspan hR hT ho]; omega
end SepSetup
theorem FsSep.exists_curve (hτ : τ.IsGood) (hspan : ∀ v : M.Vertex, ∃ d ∈ St.A, M.vert d = v)
    {B : Finset D} (hB : M.IsFamily B) (hBY : det (τ.cls B) St.Y = det (τ.cls St.A) St.Y)
    (hne : τ.cls B ≠ τ.cls St.A) (hR : St.FsSep T R) (hT : det T St.Y = 1) :
    ∃ n, ∃ S : M.VFCurve n, ∃ Λ : St.FsLift S, S.IsSimple ∧ St.FsTransverse S ∧
      τ.curveCls S = St.Y ∧ ((n + 1 : ℕ) : ℤ) = det (τ.cls St.A) St.Y ∧
      (∀ g, Λ.Right g ↔ g ∈ R) ∧ (∀ r, Λ.idx r = sIdx n r) ∧
      (∀ r, St.H (S.outC (Λ.idx r), Λ.pos r) = r + 1) := by
  set U := fsSepSetup hspan hR hT with hU
  obtain ⟨n, S, Λ', hcls, hn, hX, hidx, hHo⟩ := fs_exists_curve_lift U
  have hcls' : τ.curveCls S = St.Y := hcls
  have hn' : ((n + 1 : ℕ) : ℤ) = det (τ.cls St.A) St.Y := hn
  let Λ : St.FsLift S :=
    { idx := Λ'.idx, pos := Λ'.pos, o := Λ'.o, o_mem := Λ'.o_mem, o_vert := Λ'.o_vert,
      idx_succ := Λ'.idx_succ, pos_succ := Λ'.pos_succ, row := Λ'.row }
  have hsepR : ∀ r, Λ.sep r ∈ R ∧ St.gNext.symm (Λ.sep r) ∉ R := by
    intro r
    obtain ⟨ho, h1, h2⟩ := fsSepSetup_isX hspan hR hT (hX r)
    exact ⟨h1, h2⟩
  refine ⟨n, S, Λ, ?_, fun i => ?_, hcls', hn', fun g => ⟨?_, ?_⟩, hidx, hHo⟩
  · refine isSimple_of_card τ (fs_primitive hT) (fun m S' => det_cls_curveCls_le hτ St.hA S')
      (fun m S' => det_cls_curveCls_le hτ hB S') hBY hne S hcls' hn'
  · have h := tight_local hτ St.hA S (by rw [hcls']; exact hn') i
    exact ⟨h.2.1, h.2.2⟩
  · rintro ⟨m, hm⟩
    rw [← hm]
    exact hR.pow_mem (hsepR _).1 m
  · intro hg
    set r := St.gRow g with hr
    obtain ⟨k, hk⟩ := St.gSame_row (Λ.sep r) g (Λ.sep_row _)
    by_cases hk0 : 0 ≤ k
    · refine ⟨k.toNat, ?_⟩
      rw [← zpow_natCast, Int.toNat_of_nonneg hk0]
      exact hk
    · exfalso
      apply (hsepR r).2
      have e : St.gNext.symm (Λ.sep r) = (St.gNext ^ ((-k - 1).toNat : ℕ)) g := by
        rw [← hk, ← Perm.mul_apply, ← zpow_natCast,
          Int.toNat_of_nonneg (show (0 : ℤ) ≤ -k - 1 by omega), ← zpow_add]
        rw [show -k - 1 + k = -1 by ring, zpow_neg, zpow_one]
        rfl
      rw [e]
      exact hR.pow_mem hg _
end GNW.CMap.TorusCoords.TightSetup
end

-- === MOD 192: GNW.TorusFiveShortCurve ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords.TightSetup
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
public def FsHs (M : CMap D) (G : D → ℤ × ℤ) (c : D) (z : ℤ × ℤ) (c' : D) (z' : ℤ × ℤ) : Prop :=
  M.cornerFace c = M.cornerFace c' ∧ z - G (M.σ c) = z' - G (M.σ c')
lemma FsHs.shift {G : D → ℤ × ℤ} {c c' : D} {z z' : ℤ × ℤ} (h : FsHs M G c z c' z')
    (w : ℤ × ℤ) : FsHs M G c (z + w) c' (z' + w) :=
  ⟨h.1, by rw [add_sub_right_comm, h.2, add_sub_right_comm]⟩
lemma fs_per_int {α : Type*} (f : ℤ → α) (p : ℤ) (hf : ∀ r, f (r + p) = f r) :
    ∀ q r, f (r + q * p) = f r := by
  intro q
  induction q using Int.induction_on with
  | zero => intro r; simp
  | succ q ih =>
    intro r
    rw [add_mul, one_mul, ← add_assoc, hf, ih]
  | pred q ih =>
    intro r
    have := hf (r + (-(q : ℤ) - 1) * p)
    rw [add_assoc, show (-(q : ℤ) - 1) * p + p = -(q : ℤ) * p by ring, ih] at this
    exact this.symm
lemma fs_per_int_add (f : ℤ → ℤ × ℤ) (p : ℤ) (Y : ℤ × ℤ) (hf : ∀ r, f (r + p) = f r + Y) :
    ∀ q r, f (r + q * p) = f r + q • Y := by
  intro q
  induction q using Int.induction_on with
  | zero => intro r; simp
  | succ q ih =>
    intro r
    rw [add_mul, one_mul, ← add_assoc, hf, ih, add_smul, one_smul, add_assoc]
  | pred q ih =>
    intro r
    have := hf (r + (-(q : ℤ) - 1) * p)
    rw [add_assoc, show (-(q : ℤ) - 1) * p + p = -(q : ℤ) * p by ring, ih] at this
    rw [sub_smul, one_smul]
    have h2 : f (r + (-(q : ℤ) - 1) * p) = f r + -(q : ℤ) • Y - Y := by rw [this]; abel
    rw [h2]; abel
lemma fs_fin_succ_val {m : ℕ} (j : Fin (m + 1)) :
    (((j + 1 : Fin (m + 1)) : ℕ) : ℤ) = (j : ℤ) + 1 ∨
      ((((j + 1 : Fin (m + 1)) : ℕ) : ℤ) = 0 ∧ (j : ℤ) + 1 = (m : ℤ) + 1) := by
  rw [Fin.val_add_one]
  split_ifs with h
  · right
    refine ⟨rfl, ?_⟩
    rw [h, Fin.val_last]
  · left
    simp
theorem fs_curve_of_rows (U : τ.TightSetup) (m : ℕ) (Yc : ℤ × ℤ) (r₀ : ℤ)
    (o : ℤ → D) (z : ℤ → ℤ × ℤ) (ci co : ℤ → D)
    (hpo : ∀ r, o (r + ((m : ℤ) + 1)) = o r)
    (hpz : ∀ r, z (r + ((m : ℤ) + 1)) = z r + Yc)
    (hpi : ∀ r, ci (r + ((m : ℤ) + 1)) = ci r)
    (hpc : ∀ r, co (r + ((m : ℤ) + 1)) = co r)
    (hmem : ∀ r, o r ∈ U.A) (hrow : ∀ r, U.lev (o r) (z r) = r)
    (hvi : ∀ r, M.vert (ci r) = M.vert (o r)) (hvo : ∀ r, M.vert (co r) = M.vert (o r))
    (hne : ∀ r, ci r ≠ co r)
    (hhs : ∀ r, FsHs M U.G (co r) (z r) (ci (r + 1)) (z (r + 1))) :
    ∃ S : M.VFCurve m, ∃ Λ : U.FsLift S, τ.curveCls S = Yc ∧ (∀ r, Λ.o r = o r) ∧
      (∀ r, Λ.pos r = z r) ∧ (∀ r, S.inC (Λ.idx r) = ci r ∧ S.outC (Λ.idx r) = co r) := by
  have hpi' := fs_per_int ci _ hpi
  have hpc' := fs_per_int co _ hpc
  have hpo' := fs_per_int o _ hpo
  have hpz' := fs_per_int_add z _ Yc hpz
  have hnext : ∀ j : Fin (m + 1), ci (r₀ + (((j + 1 : Fin (m + 1)) : ℕ) : ℤ)) =
      ci (r₀ + (j : ℤ) + 1) := by
    intro j
    rcases fs_fin_succ_val j with h | ⟨h1, h2⟩
    · rw [h, add_assoc]
    · rw [h1, add_zero, add_assoc, h2]
      have := hpi r₀
      exact this.symm
  let S : M.VFCurve m :=
    { inC := fun j => ci (r₀ + (j : ℤ))
      outC := fun j => co (r₀ + (j : ℤ))
      same_vertex := fun j => (M.vert_eq_iff _ _).1 ((hvi _).trans (hvo _).symm)
      ne := fun j => hne _
      same_face := fun j => by
        show M.cornerFace (co (r₀ + (j : ℤ))) = M.cornerFace (ci (r₀ + (((j + 1 : Fin (m + 1)) : ℕ) : ℤ)))
        rw [hnext]
        exact (hhs _).1 }
  have hseg : ∀ j : Fin (m + 1), τ.segDisp S j = z (r₀ + (j : ℤ) + 1) - z (r₀ + (j : ℤ)) := by
    intro j
    have e1 : τ.segDisp S j = U.G (M.σ (S.inC (j + 1))) - U.G (M.σ (S.outC j)) := by
      unfold TorusCoords.segDisp
      rw [← S.pow_segLen j, potential_pow U.hG]
      abel
    rw [e1]
    show U.G (M.σ (ci (r₀ + (((j + 1 : Fin (m + 1)) : ℕ) : ℤ)))) - U.G (M.σ (co (r₀ + (j : ℤ)))) = _
    rw [hnext]
    have h := (hhs (r₀ + (j : ℤ))).2
    calc U.G (M.σ (ci (r₀ + (j : ℤ) + 1))) - U.G (M.σ (co (r₀ + (j : ℤ))))
        = (z (r₀ + (j : ℤ)) - U.G (M.σ (co (r₀ + (j : ℤ))))) -
            (z (r₀ + (j : ℤ)) - U.G (M.σ (ci (r₀ + (j : ℤ) + 1)))) := by abel
      _ = (z (r₀ + (j : ℤ) + 1) - U.G (M.σ (ci (r₀ + (j : ℤ) + 1)))) -
            (z (r₀ + (j : ℤ)) - U.G (M.σ (ci (r₀ + (j : ℤ) + 1)))) := by rw [h]
      _ = _ := by abel
  have hdec : ∀ r : ℤ, r = r₀ + ((sIdx m (r - r₀) : ℕ) : ℤ) + ((r - r₀) / ((m : ℤ) + 1)) *
      ((m : ℤ) + 1) := by
    intro r
    have := fs_sIdx_decomp m (r - r₀)
    linarith
  let Λ : U.FsLift S :=
    { idx := fun r => sIdx m (r - r₀)
      pos := z
      o := o
      o_mem := hmem
      o_vert := fun r => by
        show M.vert (o r) = M.vert (ci (r₀ + ((sIdx m (r - r₀) : ℕ) : ℤ)))
        rw [hvi]
        conv_lhs => rw [hdec r]
        rw [hpo']
      idx_succ := fun r => by
        show sIdx m (r + 1 - r₀) = sIdx m (r - r₀) + 1
        rw [show r + 1 - r₀ = (r - r₀) + 1 by ring, fs_sIdx_succ]
      pos_succ := fun r => by
        show z (r + 1) = z r + τ.segDisp S (sIdx m (r - r₀))
        rw [hseg]
        set q := (r - r₀) / ((m : ℤ) + 1)
        set j := ((sIdx m (r - r₀) : ℕ) : ℤ)
        have e1 : r = r₀ + j + q * ((m : ℤ) + 1) := hdec r
        have e2 : r + 1 = r₀ + j + 1 + q * ((m : ℤ) + 1) := by linarith
        rw [e2, hpz', e1, hpz']
        abel
      row := hrow }
  refine ⟨S, Λ, ?_, fun r => rfl, fun r => rfl, fun r => ⟨?_, ?_⟩⟩
  · rw [show τ.curveCls S = ∑ j, τ.segDisp S j from rfl, Finset.sum_congr rfl fun j _ => hseg j,
      Fin.sum_univ_eq_sum_range (fun k : ℕ => z (r₀ + (k : ℤ) + 1) - z (r₀ + (k : ℤ))) (m + 1)]
    have h2 := Finset.sum_range_sub (fun k : ℕ => z (r₀ + (k : ℤ))) (m + 1)
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, ← add_assoc] at h2
    rw [h2, add_assoc, hpz r₀]
    abel
  · show ci (r₀ + ((sIdx m (r - r₀) : ℕ) : ℤ)) = ci r
    conv_rhs => rw [hdec r]
    rw [hpi']
  · show co (r₀ + ((sIdx m (r - r₀) : ℕ) : ℤ)) = co r
    conv_rhs => rw [hdec r]
    rw [hpc']
public def fsExt {α : Type*} (β : ℤ) (r₀ : ℤ) (f : ℤ → α) (r : ℤ) : α := f (r₀ + (r - r₀) % β)
public def fsExtZ (β : ℤ) (r₀ : ℤ) (Yc : ℤ × ℤ) (f : ℤ → ℤ × ℤ) (r : ℤ) : ℤ × ℤ :=
  f (r₀ + (r - r₀) % β) + ((r - r₀) / β) • Yc
lemma fsExt_per {α : Type*} {β : ℤ} (r₀ : ℤ) (f : ℤ → α) (r : ℤ) :
    fsExt β r₀ f (r + β) = fsExt β r₀ f r := by
  unfold fsExt
  rw [show r + β - r₀ = (r - r₀) + 1 * β by ring, Int.add_mul_emod_self_right]
lemma fsExtZ_per {β : ℤ} (hβ : 0 < β) (r₀ : ℤ) (Yc : ℤ × ℤ) (f : ℤ → ℤ × ℤ) (r : ℤ) :
    fsExtZ β r₀ Yc f (r + β) = fsExtZ β r₀ Yc f r + Yc := by
  unfold fsExtZ
  rw [show r + β - r₀ = (r - r₀) + 1 * β by ring, Int.add_mul_emod_self_right,
    Int.add_mul_ediv_right _ _ hβ.ne', add_smul, one_smul, add_assoc]
lemma fsExt_base {α : Type*} {β : ℤ} {r₀ : ℤ} (f : ℤ → α) {r : ℤ} (h1 : r₀ ≤ r) (h2 : r < r₀ + β) :
    fsExt β r₀ f r = f r := by
  unfold fsExt
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  congr 1
  ring
lemma fsExtZ_base {β : ℤ} {r₀ : ℤ} (Yc : ℤ × ℤ) (f : ℤ → ℤ × ℤ) {r : ℤ} (h1 : r₀ ≤ r)
    (h2 : r < r₀ + β) : fsExtZ β r₀ Yc f r = f r := by
  unfold fsExtZ
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega),
    zero_smul, add_zero]
  congr 1
  ring
lemma fsExt_hs {β : ℤ} (hβ : 0 < β) (r₀ : ℤ) (Yc : ℤ × ℤ) (G : D → ℤ × ℤ) (z : ℤ → ℤ × ℤ)
    (ci co : ℤ → D)
    (hbase : ∀ r, r₀ ≤ r → r + 1 < r₀ + β → FsHs M G (co r) (z r) (ci (r + 1)) (z (r + 1)))
    (hwrap : FsHs M G (co (r₀ + β - 1)) (z (r₀ + β - 1)) (ci r₀) (z r₀ + Yc)) (r : ℤ) :
    FsHs M G (fsExt β r₀ co r) (fsExtZ β r₀ Yc z r) (fsExt β r₀ ci (r + 1))
      (fsExtZ β r₀ Yc z (r + 1)) := by
  unfold fsExt fsExtZ
  set j := (r - r₀) % β with hj
  set q := (r - r₀) / β with hq
  have hj0 : 0 ≤ j := Int.emod_nonneg _ hβ.ne'
  have hjβ : j < β := Int.emod_lt_of_pos _ hβ
  have hdec : r - r₀ = j + q * β := by
    have := Int.emod_add_mul_ediv (r - r₀) β
    rw [← hj, ← hq] at this
    linarith [mul_comm β q]
  by_cases hlast : j + 1 < β
  · have e1 : (r + 1 - r₀) % β = j + 1 := by
      rw [show r + 1 - r₀ = (j + 1) + q * β by linarith, Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (by omega) hlast]
    have e2 : (r + 1 - r₀) / β = q := by
      rw [show r + 1 - r₀ = (j + 1) + q * β by linarith, Int.add_mul_ediv_right _ _ hβ.ne',
        Int.ediv_eq_zero_of_lt (by omega) hlast, zero_add]
    rw [e1, e2, show r₀ + (j + 1) = r₀ + j + 1 by ring]
    exact (hbase (r₀ + j) (by omega) (by omega)).shift _
  · have hjl : j = β - 1 := by omega
    have e1 : (r + 1 - r₀) % β = 0 := by
      rw [show r + 1 - r₀ = (q + 1) * β by rw [add_mul, one_mul]; linarith,
        Int.mul_emod_left]
    have e2 : (r + 1 - r₀) / β = q + 1 := by
      rw [show r + 1 - r₀ = (q + 1) * β by rw [add_mul, one_mul]; linarith,
        Int.mul_ediv_cancel _ hβ.ne']
    rw [e1, e2, add_zero, hjl, add_smul, one_smul, ← add_assoc,
      show r₀ + (β - 1) = r₀ + β - 1 by ring]
    have := hwrap.shift (q • Yc)
    rw [add_right_comm] at this
    exact this
lemma fs_segDisp_eq (U : τ.TightSetup) {n : ℕ} (S : M.VFCurve n) (i : Fin (n + 1)) :
    τ.segDisp S i = U.G (M.σ (S.inC (i + 1))) - U.G (M.σ (S.outC i)) := by
  unfold TorusCoords.segDisp
  rw [← S.pow_segLen i, potential_pow U.hG]
  abel
lemma fs_ofNat_succ (n t : ℕ) : Fin.ofNat (n + 1) (t + 1) = Fin.ofNat (n + 1) t + 1 := by
  apply Fin.ext
  rw [Fin.val_add]
  exact Nat.add_mod t 1 (n + 1)
namespace FsLift
variable {U : τ.TightSetup} {n : ℕ} {S : M.VFCurve n} (Λ : U.FsLift S)
lemma hs (r : ℤ) :
    FsHs M U.G (S.outC (Λ.idx r)) (Λ.pos r) (S.inC (Λ.idx (r + 1))) (Λ.pos (r + 1)) := by
  refine ⟨?_, ?_⟩
  · rw [Λ.idx_succ]; exact S.same_face _
  · rw [Λ.pos_succ, fs_segDisp_eq U S, Λ.idx_succ]
    abel
lemma idx_add (r : ℤ) : ∀ t : ℕ, Λ.idx (r + t) = Λ.idx r + Fin.ofNat (n + 1) t
  | 0 => by
    have e : Fin.ofNat (n + 1) 0 = 0 := Fin.ext (by simp)
    simp [e]
  | t + 1 => by
    rw [Nat.cast_succ, ← add_assoc, Λ.idx_succ, idx_add r t, fs_ofNat_succ, add_assoc]
lemma idx_period (r : ℤ) : Λ.idx (r + ((n : ℤ) + 1)) = Λ.idx r := by
  have h := Λ.idx_add r (n + 1)
  have e : Fin.ofNat (n + 1) (n + 1) = 0 := Fin.ext (by simp)
  rw [e, add_zero] at h
  have e2 : r + ((n : ℤ) + 1) = r + ((n + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e2, h]
lemma pos_add (r : ℤ) : ∀ t : ℕ, Λ.pos (r + t) =
    Λ.pos r + ∑ j ∈ Finset.range t, τ.segDisp S (Λ.idx (r + j))
  | 0 => by simp
  | t + 1 => by
    rw [Nat.cast_succ, ← add_assoc, Λ.pos_succ, pos_add r t, Finset.sum_range_succ, add_assoc]
lemma pos_period (r : ℤ) : Λ.pos (r + ((n : ℤ) + 1)) = Λ.pos r + τ.curveCls S := by
  have h := Λ.pos_add r (n + 1)
  have e2 : r + ((n : ℤ) + 1) = r + ((n + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e2, h]
  congr 1
  show ∑ j ∈ Finset.range (n + 1), τ.segDisp S (Λ.idx (r + j)) = ∑ i, τ.segDisp S i
  rw [Finset.sum_range (fun j => τ.segDisp S (Λ.idx (r + j)))]
  have e : ∀ j : Fin (n + 1), Λ.idx (r + ((j : ℕ) : ℤ)) = Λ.idx r + j := fun j => by
    rw [Λ.idx_add r j]
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt j.isLt)
  simp_rw [e]
  exact Equiv.sum_comp (Equiv.addLeft (Λ.idx r)) (fun i => τ.segDisp S i)
lemma o_period (r : ℤ) :
    Λ.o (r + ((n : ℤ) + 1)) = Λ.o r := by
  apply U.hA.out_unique (Λ.o_mem _) (Λ.o_mem _)
  rw [Λ.o_vert, Λ.o_vert, Λ.idx_period]
end FsLift
end GNW.CMap.TorusCoords.TightSetup
end

-- === MOD 193: GNW.TorusFiveShortSimple ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
theorem fs_lattice {Y XA XB Z₁ Z₂ : ℤ × ℤ} (hΔp : Lattice.Primitive (XA - XB))
    (hΔ : det (XA - XB) Y = 1) (hle : det XA Y ≤ det XA (XA - XB)) {c₁ c₂ : ℤ}
    (hc : c₁ + c₂ ≤ det XA Y) (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hA₁ : det XA Z₁ ≤ c₁)
    (hA₂ : det XA Z₂ ≤ c₂) (hB₁ : det XB Z₁ ≤ c₁) (hB₂ : det XB Z₂ ≤ c₂) (hZ : Z₁ + Z₂ = Y) :
    False := by
  have eA : det XA Y = det XA Z₁ + det XA Z₂ := by rw [← hZ, det_add_right]
  have eΔ : det (XA - XB) Y = det (XA - XB) Z₁ + det (XA - XB) Z₂ := by rw [← hZ, det_add_right]
  have a1 : det XA Z₁ = c₁ := by linarith
  have a2 : det XA Z₂ = c₂ := by linarith
  have d1 : 0 ≤ det (XA - XB) Z₁ := by rw [tdet_sub_left]; linarith
  have d2 : 0 ≤ det (XA - XB) Z₂ := by rw [tdet_sub_left]; linarith
  have key : ∀ Z : ℤ × ℤ, det (XA - XB) Z = 0 → 1 ≤ det XA Z → det XA Y ≤ det XA Z := by
    intro Z hZ0 h1
    obtain ⟨t, rfl⟩ := Lattice.eq_smul_of_det_eq_zero hΔp (V := Z) (by
      simp only [Lattice.det]
      simp only [det] at hZ0
      linarith)
    have e : det XA (t • (XA - XB)) = t * det XA (XA - XB) := by
      simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [e] at h1 ⊢
    have hpos : 0 < det XA (XA - XB) := by linarith
    have ht : 1 ≤ t := by
      by_contra h
      push_neg at h
      nlinarith
    nlinarith
  rcases (show det (XA - XB) Z₁ = 0 ∨ det (XA - XB) Z₂ = 0 by omega) with h | h
  · have := key Z₁ h (by linarith)
    linarith
  · have := key Z₂ h (by linarith)
    linarith
theorem fs_split (τ : M.TorusCoords) {Y XA XB : ℤ × ℤ} (hY : Lattice.Primitive Y)
    (hwdA : ∀ m (S : M.VFCurve m), det XA (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hwdB : ∀ m (S : M.VFCurve m), det XB (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hΔp : Lattice.Primitive (XA - XB)) (hΔ : det (XA - XB) Y = 1)
    (hle : det XA Y ≤ det XA (XA - XB)) {n : ℕ} (hn : ((n + 1 : ℕ) : ℤ) = det XA Y)
    (hmin : ∀ m (S' : M.VFCurve m), τ.curveCls S' = Y → n ≤ m)
    {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d)
    (l₁ l₂ : List (D × D)) (F₁ F₂ : M.Face) (h₁ : tspChain M F₁ l₁ F₁)
    (h₂ : tspChain M F₂ l₂ F₂)
    (hsc₁ : ∀ p ∈ l₁, M.σ.SameCycle p.1 p.2) (hsc₂ : ∀ p ∈ l₂, M.σ.SameCycle p.1 p.2)
    (hlen : l₁.length + l₂.length = n + 1) (hpos₁ : 1 ≤ l₁.length) (hpos₂ : 1 ≤ l₂.length)
    (hsum : (l₁.map (tspK M G)).sum + (l₂.map (tspK M G)).sum = Y) : False := by
  rcases tsp_curve_or_zero τ hG l₁ F₁ h₁ hsc₁ with z₁ | ⟨m₁, hm₁, S₁, hS₁⟩ <;>
    rcases tsp_curve_or_zero τ hG l₂ F₂ h₂ hsc₂ with z₂ | ⟨m₂, hm₂, S₂, hS₂⟩
  · exact hY.ne_zero (by rw [← hsum, z₁, z₂, add_zero])
  · have := hmin m₂ S₂ (by rw [hS₂, ← hsum, z₁, zero_add])
    omega
  · have := hmin m₁ S₁ (by rw [hS₁, ← hsum, z₂, add_zero])
    omega
  · refine fs_lattice hΔp hΔ hle (c₁ := (m₁ : ℤ) + 1) (c₂ := (m₂ : ℤ) + 1) ?_ (by omega)
      (by omega) (hwdA m₁ S₁) (hwdA m₂ S₂) (hwdB m₁ S₁) (hwdB m₂ S₂)
      (by rw [hS₁, hS₂, hsum])
    rw [← hn]
    push_cast
    omega
theorem fs_isSimple_of_card (τ : M.TorusCoords) {Y XA XB : ℤ × ℤ} (hY : Lattice.Primitive Y)
    (hwdA : ∀ m (S : M.VFCurve m), det XA (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hwdB : ∀ m (S : M.VFCurve m), det XB (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hΔp : Lattice.Primitive (XA - XB)) (hΔ : det (XA - XB) Y = 1)
    (hle : det XA Y ≤ det XA (XA - XB))
    {n : ℕ} (S : M.VFCurve n) (hS : τ.curveCls S = Y) (hn : ((n + 1 : ℕ) : ℤ) = det XA Y) :
    S.IsSimple := by
  have hmin : ∀ m (S' : M.VFCurve m), τ.curveCls S' = Y → n ≤ m := by
    intro m S' hS'
    have h := hwdA m S'
    rw [hS', ← hn] at h
    push_cast at h
    omega
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  have hsplit := fs_split τ hY hwdA hwdB hΔp hΔ hle hn hmin hG
  have hsum : ∀ a, (((List.range' a (n + 1)).map (tspF S)).map (tspK M G)).sum = Y :=
    fun a => (tspF_sum τ hG S a).trans hS
  have hmemsc : ∀ (a len : ℕ), ∀ p ∈ (List.range' a len).map (tspF S),
      M.σ.SameCycle p.1 p.2 := by
    intro a len p hp
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hp
    exact tspF_sc S k
  have vkey : ∀ a b : ℕ, a < b → b ≤ n →
      M.vert (tspF S a).1 = M.vert (tspF S b).1 → False := by
    intro a b hab hbn hv
    have hsc := (M.vert_eq_iff _ _).1 hv
    have c1 := tspF_chain S (a + 1) (b - a - 1)
    rw [show a + 1 + (b - a - 1) = b by omega, ← tspF_face S a] at c1
    have c2 := tspF_chain S (b + 1) (n + a - b)
    rw [show b + 1 + (n + a - b) = a + (n + 1) by omega, tspF_per, ← tspF_face S b] at c2
    have hs := hsum a
    rw [List.map_map, show n + 1 = b - a - 1 + 1 + (n + a - b + 1) by omega, tsp_sum_split4,
      show a + (b - a - 1 + 1) = b by omega] at hs
    refine hsplit (((tspF S b).1, (tspF S a).2) :: (List.range' (a + 1) (b - a - 1)).map (tspF S))
      (((tspF S a).1, (tspF S b).2) :: (List.range' (b + 1) (n + a - b)).map (tspF S))
      (M.cornerFace (tspF S b).1) (M.cornerFace (tspF S a).1)
      (tspChain_cons.2 ⟨rfl, c1⟩) (tspChain_cons.2 ⟨rfl, c2⟩) ?_ ?_ ?_ (by simp) (by simp) ?_
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hsc.symm.trans (tspF_sc S a)
      · exact hmemsc _ _ p hp
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hsc.trans (tspF_sc S b)
      · exact hmemsc _ _ p hp
    · simp only [List.length_cons, List.length_map, List.length_range']
      omega
    · rw [← hs]
      simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_apply, tspK]
      abel
  have fkey : ∀ a b : ℕ, a < b → b ≤ n →
      M.cornerFace (tspF S a).2 = M.cornerFace (tspF S b).2 → False := by
    intro a b hab hbn hf
    have c1 := tspF_chain S (a + 1) (b - a)
    rw [show a + 1 + (b - a) = b + 1 by omega, ← tspF_face S b, ← hf, tspF_face S a] at c1
    have c2 := tspF_chain S (b + 1) (n + 1 - (b - a))
    rw [show b + 1 + (n + 1 - (b - a)) = a + 1 + (n + 1) by omega, tspF_per, ← tspF_face S b,
      ← hf, tspF_face S a] at c2
    have hs := hsum (a + 1)
    rw [List.map_map, show n + 1 = (b - a) + (n + 1 - (b - a)) by omega, tsp_sum_range'_add,
      show a + 1 + (b - a) = b + 1 by omega] at hs
    refine hsplit ((List.range' (a + 1) (b - a)).map (tspF S))
      ((List.range' (b + 1) (n + 1 - (b - a))).map (tspF S))
      (M.cornerFace (tspF S (a + 1)).1) (M.cornerFace (tspF S (a + 1)).1) c1 c2
      (hmemsc _ _) (hmemsc _ _) ?_ ?_ ?_ ?_
    · simp only [List.length_map, List.length_range']
      omega
    · simp only [List.length_map, List.length_range']
      omega
    · simp only [List.length_map, List.length_range']
      omega
    · rw [List.map_map, List.map_map]
      exact hs
  show Injective S.vertex ∧ Injective S.face
  refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
  · by_contra hij'
    have hne' : i.val ≠ j.val := fun h => hij' (Fin.ext h)
    have hv : ∀ k : Fin (n + 1), S.vertex k = M.vert (tspF S k.val).1 := fun k => by
      simp only [tspF_val, VFCurve.vertex]
    rw [hv, hv] at hij
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · exact vkey _ _ h (Nat.le_of_lt_succ j.isLt) hij
    · exact vkey _ _ h (Nat.le_of_lt_succ i.isLt) hij.symm
  · by_contra hij'
    have hne' : i.val ≠ j.val := fun h => hij' (Fin.ext h)
    have hv : ∀ k : Fin (n + 1), S.face k = M.cornerFace (tspF S k.val).2 := fun k => by
      simp only [tspF_val, VFCurve.face]
    rw [hv, hv] at hij
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · exact fkey _ _ h (Nat.le_of_lt_succ j.isLt) hij
    · exact fkey _ _ h (Nat.le_of_lt_succ i.isLt) hij.symm
end GNW.CMap.TorusCoords
end

-- === MOD 194: GNW.TorusFiveShortBarrier ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords.TightSetup
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
public structure FsBarrier (St : τ.TightSetup) {n : ℕ} (S : M.VFCurve n) (Λ : St.FsLift S)
    (T : ℤ × ℤ) where
  u : ℤ
  v : ℤ
  hvu : v < u
  hlen : u - v < det (τ.cls St.A) (St.Y - T)
  w : ℤ → D
  wz : ℤ → ℤ × ℤ
  cl : ℤ → D
  ch : ℤ → D
  w_mem : ∀ r, v < r → r ≤ u → w r ∈ St.A
  w_row : ∀ r, v < r → r ≤ u → St.lev (w r) (wz r) = r
  cl_vert : ∀ r, v < r → r ≤ u → M.vert (cl r) = M.vert (w r)
  ch_vert : ∀ r, v < r → r ≤ u → M.vert (ch r) = M.vert (w r)
  ne : ∀ r, v < r → r ≤ u → cl r ≠ ch r
  link : ∀ r, v < r → r < u → FsHs M St.G (ch r) (wz r) (cl (r + 1)) (wz (r + 1))
  top : FsHs M St.G (ch u) (wz u) (S.inC (Λ.idx (u + 1))) (Λ.pos (u + 1))
  bot : FsHs M St.G (S.outC (Λ.idx (v - det (τ.cls St.A) T)))
    (Λ.pos (v - det (τ.cls St.A) T) + T) (cl (v + 1)) (wz (v + 1))
namespace FsBarrier
variable {St : τ.TightSetup} {n : ℕ} {S : M.VFCurve n} {Λ : St.FsLift S} {T : ℤ × ℤ}
  (Br : St.FsBarrier S Λ T)
public noncomputable def bo (r : ℤ) : D := if r ≤ Br.u then Br.w r else Λ.o r
public noncomputable def bz (r : ℤ) : ℤ × ℤ := if r ≤ Br.u then Br.wz r else Λ.pos r
public noncomputable def bci (r : ℤ) : D := if r ≤ Br.u then Br.cl r else S.inC (Λ.idx r)
public noncomputable def bco (r : ℤ) : D := if r ≤ Br.u then Br.ch r else S.outC (Λ.idx r)
lemma fs_ext_decomp {β : ℤ} (hβ : 0 < β) (r₀ r : ℤ) :
    r = (r₀ + (r - r₀) % β) + ((r - r₀) / β) * β ∧ r₀ ≤ r₀ + (r - r₀) % β ∧
      r₀ + (r - r₀) % β < r₀ + β := by
  have h1 := Int.emod_add_mul_ediv (r - r₀) β
  have h2 := Int.emod_nonneg (r - r₀) hβ.ne'
  have h3 := Int.emod_lt_of_pos (r - r₀) hβ
  refine ⟨?_, by omega, by omega⟩
  linarith [mul_comm β ((r - r₀) / β)]
variable (hτ : τ.IsGood) (hcS : τ.curveCls S = St.Y)
  (hnS : ((n + 1 : ℕ) : ℤ) = det (τ.cls St.A) St.Y)
  {B : Finset D} (hB : M.IsFamily B) (hAB : τ.cls St.A - τ.cls B = St.Y)
  (hT : det T St.Y = 1) (hσ : 0 ≤ det (τ.cls St.A) T)
include hτ hcS hnS hB hAB hT hσ
theorem exists_curve :
    ∃ m, ∃ S₂ : M.VFCurve m, ∃ Λ₂ : St.FsLift S₂, S₂.IsSimple ∧ St.FsTransverse S₂ ∧
      (∀ r, Br.u < r → r ≤ Br.v + det (τ.cls St.A) (St.Y - T) → Λ₂.sep r = Λ.sep r) ∧
      (∀ r, Br.u - det (τ.cls St.A) (St.Y - T) < r → r ≤ Br.v →
        Λ₂.sep r = St.gAdd (Λ.sep (r - det (τ.cls St.A) T)) T) ∧
      (∀ r, Br.u < r → r ≤ Br.v + det (τ.cls St.A) (St.Y - T) →
        S₂.inC (Λ₂.idx r) = S.inC (Λ.idx r) ∧ S₂.outC (Λ₂.idx r) = S.outC (Λ.idx r)) ∧
      (∀ r, Br.u - det (τ.cls St.A) (St.Y - T) < r → r ≤ Br.v →
        S₂.inC (Λ₂.idx r) = S.inC (Λ.idx (r - det (τ.cls St.A) T)) ∧
        S₂.outC (Λ₂.idx r) = S.outC (Λ.idx (r - det (τ.cls St.A) T))) := by
  set β := det (τ.cls St.A) (St.Y - T) with hβdef
  set σ := det (τ.cls St.A) T with hσdef
  set N := det (τ.cls St.A) St.Y with hNdef
  have hβN : β = N - σ := by rw [hβdef, det_sub_right]
  have hβpos : 0 < β := by have := Br.hvu; have := Br.hlen; omega
  set r₀ := Br.v + 1 with hr₀
  set Yc := St.Y - T with hYc
  have base : ∀ r, r₀ ≤ r → r < r₀ + β →
      Br.bo r ∈ St.A ∧ St.lev (Br.bo r) (Br.bz r) = r ∧
      M.vert (Br.bci r) = M.vert (Br.bo r) ∧ M.vert (Br.bco r) = M.vert (Br.bo r) ∧
      Br.bci r ≠ Br.bco r := by
    intro r h1 h2
    by_cases hu : r ≤ Br.u
    · simp only [bo, bz, bci, bco, if_pos hu]
      have hv : Br.v < r := by omega
      exact ⟨Br.w_mem r hv hu, Br.w_row r hv hu, Br.cl_vert r hv hu, Br.ch_vert r hv hu,
        Br.ne r hv hu⟩
    · simp only [bo, bz, bci, bco, if_neg hu]
      exact ⟨Λ.o_mem r, Λ.row r, (Λ.o_vert r).symm, (S.fsVert_outC _).trans (Λ.o_vert r).symm,
        S.ne _⟩
  let o := fsExt β r₀ Br.bo
  let z := fsExtZ β r₀ Yc Br.bz
  let ci := fsExt β r₀ Br.bci
  let co := fsExt β r₀ Br.bco
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) + 1 = β := ⟨(β - 1).toNat, by omega⟩
  have hgen : ∀ r, ∃ r', r₀ ≤ r' ∧ r' < r₀ + β ∧ ∃ q : ℤ, r = r' + q * β ∧
      o r = Br.bo r' ∧ z r = Br.bz r' + q • Yc ∧ ci r = Br.bci r' ∧ co r = Br.bco r' := by
    intro r
    obtain ⟨h1, h2, h3⟩ := fs_ext_decomp hβpos r₀ r
    exact ⟨_, h2, h3, _, h1, rfl, rfl, rfl, rfl⟩
  have hlevYc : ∀ (d : D) (x : ℤ × ℤ) (q : ℤ), St.lev d (x + q • Yc) = St.lev d x + q * β := by
    intro d x q
    rw [St.lev_shift]
    simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hβdef, hYc]
    ring
  have hpo : ∀ r, o (r + ((m : ℤ) + 1)) = o r := fun r => by rw [hm]; exact fsExt_per r₀ _ r
  have hpz : ∀ r, z (r + ((m : ℤ) + 1)) = z r + Yc := fun r => by
    rw [hm]; exact fsExtZ_per hβpos r₀ Yc _ r
  have hpi : ∀ r, ci (r + ((m : ℤ) + 1)) = ci r := fun r => by rw [hm]; exact fsExt_per r₀ _ r
  have hpc : ∀ r, co (r + ((m : ℤ) + 1)) = co r := fun r => by rw [hm]; exact fsExt_per r₀ _ r
  have hmem : ∀ r, o r ∈ St.A := fun r => by
    obtain ⟨r', h1, h2, q, -, ho, -⟩ := hgen r
    rw [ho]; exact (base r' h1 h2).1
  have hrow : ∀ r, St.lev (o r) (z r) = r := fun r => by
    obtain ⟨r', h1, h2, q, hr, ho, hz, -⟩ := hgen r
    rw [ho, hz, hlevYc, (base r' h1 h2).2.1, hr]
  have hvi : ∀ r, M.vert (ci r) = M.vert (o r) := fun r => by
    obtain ⟨r', h1, h2, q, -, ho, -, hi, -⟩ := hgen r
    rw [ho, hi]; exact (base r' h1 h2).2.2.1
  have hvo : ∀ r, M.vert (co r) = M.vert (o r) := fun r => by
    obtain ⟨r', h1, h2, q, -, ho, -, -, hc⟩ := hgen r
    rw [ho, hc]; exact (base r' h1 h2).2.2.2.1
  have hne : ∀ r, ci r ≠ co r := fun r => by
    obtain ⟨r', h1, h2, q, -, -, -, hi, hc⟩ := hgen r
    rw [hi, hc]; exact (base r' h1 h2).2.2.2.2
  have hbase : ∀ r, r₀ ≤ r → r + 1 < r₀ + β →
      FsHs M St.G (Br.bco r) (Br.bz r) (Br.bci (r + 1)) (Br.bz (r + 1)) := by
    intro r h1 h2
    by_cases hu : r + 1 ≤ Br.u
    · have hu' : r ≤ Br.u := by omega
      simp only [bco, bz, bci, if_pos hu, if_pos hu']
      exact Br.link r (by omega) (by omega)
    · by_cases hu' : r ≤ Br.u
      · have hru : r = Br.u := by omega
        simp only [bco, bz, bci, if_neg hu, if_pos hu']
        rw [hru]
        exact Br.top
      · simp only [bco, bz, bci, if_neg hu, if_neg hu']
        exact Λ.hs r
  have hwrap : FsHs M St.G (Br.bco (r₀ + β - 1)) (Br.bz (r₀ + β - 1)) (Br.bci r₀)
      (Br.bz r₀ + Yc) := by
    have hu1 : ¬ (r₀ + β - 1 ≤ Br.u) := by have := Br.hlen; omega
    have hu2 : r₀ ≤ Br.u := by have := Br.hvu; omega
    simp only [bco, bz, bci, if_neg hu1, if_pos hu2]
    have e1 : r₀ + β - 1 = (Br.v - σ) + ((n : ℤ) + 1) := by push_cast at hnS; omega
    rw [e1, Λ.idx_period, Λ.pos_period, hcS]
    have := Br.bot.shift Yc
    rw [hYc, add_assoc, add_sub_cancel] at this
    exact this
  have hhs : ∀ r, FsHs M St.G (co r) (z r) (ci (r + 1)) (z (r + 1)) :=
    fsExt_hs hβpos r₀ Yc St.G Br.bz Br.bci Br.bco hbase hwrap
  obtain ⟨S₂, Λ₂, hcls, hΛo, hΛpos, hcorn⟩ := fs_curve_of_rows St m Yc r₀ o z ci co hpo hpz hpi hpc
    hmem hrow hvi hvo hne hhs
  have hn₂ : (((m + 1 : ℕ)) : ℤ) = det (τ.cls St.A) (τ.curveCls S₂) := by
    rw [hcls]; push_cast; rw [hm]
  refine ⟨m, S₂, Λ₂, ?_, fun i => ?_, ?_, ?_, ?_, ?_⟩
  ·
    have hTY : det T Yc = 1 := by rw [hYc, det_sub_right, det_self, sub_zero]; exact hT
    have hΔ : det (τ.cls St.A - τ.cls B) Yc = 1 := by
      rw [hAB, hYc, det_sub_right, det_self, zero_sub]
      have : det St.Y T = -det T St.Y := by simp only [det]; ring
      rw [this, hT]; ring
    refine fs_isSimple_of_card τ (fs_primitive hTY)
      (fun k S' => det_cls_curveCls_le hτ St.hA S') (fun k S' => det_cls_curveCls_le hτ hB S')
      (by rw [hAB]; exact fs_primitive hT) hΔ ?_ S₂ hcls ?_
    · rw [hAB]; show β ≤ N; omega
    · rw [← hcls]; exact hn₂
  · have h := tight_local hτ St.hA S₂ hn₂ i
    exact ⟨h.2.1, h.2.2⟩
  · intro r h1 h2
    have hr1 : r₀ ≤ r := by have := Br.hvu; omega
    have hr2 : r < r₀ + β := by omega
    have hu : ¬ r ≤ Br.u := by omega
    apply Subtype.ext
    show (Λ₂.o r, Λ₂.pos r) = (Λ.o r, Λ.pos r)
    rw [hΛo, hΛpos]
    show (fsExt β r₀ Br.bo r, fsExtZ β r₀ Yc Br.bz r) = _
    rw [fsExt_base _ hr1 hr2, fsExtZ_base _ _ hr1 hr2]
    simp only [bo, bz, if_neg hu]
  · intro r h1 h2
    have := Br.hvu
    have hr1 : r₀ ≤ r + β := by omega
    have hr2 : r + β < r₀ + β := by omega
    have hu : ¬ r + β ≤ Br.u := by omega
    have eo : o r = Λ.o (r + β) := by
      have := hpo r
      rw [hm] at this
      rw [← this]
      show fsExt β r₀ Br.bo (r + β) = _
      rw [fsExt_base _ hr1 hr2]
      simp only [bo, if_neg hu]
    have ez : z r = Λ.pos (r + β) - Yc := by
      have := hpz r
      rw [hm] at this
      rw [eq_sub_iff_add_eq, ← this]
      show fsExtZ β r₀ Yc Br.bz (r + β) = _
      rw [fsExtZ_base _ _ hr1 hr2]
      simp only [bz, if_neg hu]
    have e1 : r + β = (r - σ) + ((n : ℤ) + 1) := by
      push_cast at hnS; omega
    apply Subtype.ext
    show (Λ₂.o r, Λ₂.pos r) = (Λ.o (r - σ), Λ.pos (r - σ) + T)
    rw [hΛo, hΛpos, eo, ez, e1, Λ.o_period, Λ.pos_period, hcS, hYc]
    congr 1
    abel
  · intro r h1 h2
    have hr1 : r₀ ≤ r := by have := Br.hvu; omega
    have hr2 : r < r₀ + β := by omega
    have hu : ¬ r ≤ Br.u := by omega
    rw [(hcorn r).1, (hcorn r).2]
    show fsExt β r₀ Br.bci r = _ ∧ fsExt β r₀ Br.bco r = _
    rw [fsExt_base _ hr1 hr2, fsExt_base _ hr1 hr2]
    simp only [bci, bco, if_neg hu, and_self]
  · intro r h1 h2
    have := Br.hvu
    have hr1 : r₀ ≤ r + β := by omega
    have hr2 : r + β < r₀ + β := by omega
    have hu : ¬ r + β ≤ Br.u := by omega
    have e1 : r + β = (r - σ) + ((n : ℤ) + 1) := by
      push_cast at hnS; omega
    have ei : ci r = ci (r + β) := by have := hpi r; rw [hm] at this; exact this.symm
    have eo : co r = co (r + β) := by have := hpc r; rw [hm] at this; exact this.symm
    rw [(hcorn r).1, (hcorn r).2, ei, eo]
    show fsExt β r₀ Br.bci (r + β) = _ ∧ fsExt β r₀ Br.bco (r + β) = _
    rw [fsExt_base _ hr1 hr2, fsExt_base _ hr1 hr2]
    simp only [bci, bco, if_neg hu]
    rw [e1, Λ.idx_period]
    exact ⟨rfl, rfl⟩
theorem reach_shift
    (hcross : ∀ (m : ℕ) (S' : M.VFCurve m) (c : D → ℤ), M.BalancedN c → τ.pairN c = 0 →
      S'.crossingN (M.flowN c) = 0)
    {g h : St.Gap} (hg : Λ.Right g)
    (hg1 : Br.u < St.gRow g) (hg2 : St.gRow g ≤ Br.v + det (τ.cls St.A) (St.Y - T))
    (hgh : Relation.ReflTransGen St.gArc g h)
    (hh1 : Br.u - det (τ.cls St.A) (St.Y - T) < St.gRow h) (hh2 : St.gRow h ≤ Br.v) :
    Λ.Right (St.gAdd h (-T)) := by
  obtain ⟨m, S₂, Λ₂, hS₂, htr₂, hsame, hshift, -, -⟩ :=
    Br.exists_curve hτ hcS hnS hB hAB hT hσ
  have hg₂ : Λ₂.Right g := by
    obtain ⟨k, hk⟩ := hg
    exact ⟨k, by rw [hsame _ hg1 hg2]; exact hk⟩
  have key : ∀ x, Relation.ReflTransGen St.gArc g x → Λ₂.Right x := by
    intro x hx
    induction hx with
    | refl => exact hg₂
    | tail _ hbc ih => exact Λ₂.right_closed hS₂ htr₂ (hcross m S₂) ih hbc
  obtain ⟨k, hk⟩ := key h hgh
  rw [hshift _ hh1 hh2] at hk
  refine ⟨k, ?_⟩
  have hrow : St.gRow (St.gAdd h (-T)) = St.gRow h - det (τ.cls St.A) T := by
    rw [St.gRow_add, det_neg_right]; ring
  rw [hrow]
  conv_rhs => rw [← hk]
  have e : ∀ (x : St.Gap) (w : ℤ × ℤ) (j : ℕ),
      ((St.gNext ^ j) (St.gAdd x w)).1 = (((St.gNext ^ j) x).1.1, ((St.gNext ^ j) x).1.2 + w) := by
    intro x w j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [St.fsNext_pow_succ_val, St.fsNext_pow_succ_val, ih]
      refine Prod.ext rfl ?_
      show ((St.gNext ^ j) x).1.2 + w + τ.ω ((St.gNext ^ j) x).1.1 =
        ((St.gNext ^ j) x).1.2 + τ.ω ((St.gNext ^ j) x).1.1 + w
      abel
  apply Subtype.ext
  simp only [St.gAdd_val, e, add_neg_cancel_right, Prod.mk.eta]
end FsBarrier
end GNW.CMap.TorusCoords.TightSetup
end

-- === MOD 195: GNW.TorusFiveShortWalk ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords.TightSetup
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
lemma fs_cover_phi_zpow {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d) :
    ∀ (i : ℤ) (d : D) (z : ℤ × ℤ),
      (τ.cover.φ ^ i) (d, z) = ((M.φ ^ i) d, z + (G ((M.φ ^ i) d) - G d)) := by
  intro i
  induction i using Int.induction_on with
  | zero => intro d z; simp
  | succ i ih =>
    intro d z
    rw [zpow_add_one, Perm.mul_apply, cover_φ_apply, ih, zpow_add_one, Perm.mul_apply, hG]
    refine Prod.ext rfl ?_
    simp only
    abel
  | pred i ih =>
    intro d z
    have hinv : (τ.cover.φ)⁻¹ (d, z) = (M.φ⁻¹ d, z - τ.ω (M.φ⁻¹ d)) := by
      rw [Perm.inv_eq_iff_eq, cover_φ_apply]
      refine Prod.ext ?_ ?_
      · exact (Equiv.apply_symm_apply M.φ d).symm
      · show z = z - τ.ω (M.φ⁻¹ d) + τ.ω (M.φ⁻¹ d); abel
    rw [zpow_sub_one, Perm.mul_apply, hinv, ih, zpow_sub_one, Perm.mul_apply]
    have hG' : G d = G (M.φ⁻¹ d) + τ.ω (M.φ⁻¹ d) := by
      have h0 := hG (M.φ⁻¹ d)
      rwa [show M.φ (M.φ⁻¹ d) = d from Equiv.apply_symm_apply M.φ d] at h0
    refine Prod.ext rfl ?_
    simp only
    rw [hG']
    abel
lemma fs_cover_face_eq {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d) {d d' : D}
    {z z' : ℤ × ℤ} (h : τ.cover.face (d, z) = τ.cover.face (d', z')) :
    M.face d = M.face d' ∧ z - G d = z' - G d' := by
  obtain ⟨i, hi⟩ := ((τ.cover.face_eq_iff _ _).1 h)
  rw [fs_cover_phi_zpow hG] at hi
  have h1 : (M.φ ^ i) d = d' := congrArg Prod.fst hi
  have h2 : z + (G ((M.φ ^ i) d) - G d) = z' := congrArg Prod.snd hi
  refine ⟨(M.face_eq_iff _ _).2 ⟨i, h1⟩, ?_⟩
  rw [← h2, h1]
  abel
lemma fs_hs_of_cornerFace {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d) {c c' : D}
    {z z' : ℤ × ℤ} (h : τ.cover.cornerFace (c, z) = τ.cover.cornerFace (c', z')) :
    FsHs M G c z c' z' :=
  fs_cover_face_eq hG h
lemma FsHs.symm {G : D → ℤ × ℤ} {c c' : D} {z z' : ℤ × ℤ} (h : FsHs M G c z c' z') :
    FsHs M G c' z' c z := ⟨h.1.symm, h.2.symm⟩
lemma FsHs.trans {G : D → ℤ × ℤ} {c c' c'' : D} {z z' z'' : ℤ × ℤ} (h : FsHs M G c z c' z')
    (h' : FsHs M G c' z' c'' z'') : FsHs M G c z c'' z'' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
lemma FsHs.H_eq (U : τ.TightSetup) {c c' : D} {z z' : ℤ × ℤ} (h : FsHs M U.G c z c' z') :
    U.H (c, z) = U.H (c', z') :=
  U.H_face c z c' z' h.1 h.2
variable {n : ℕ} {S : M.VFCurve n}
lemma fs_sAt_corner {X : τ.SFace S} {p : D × ℤ × ℤ} (h : τ.SAt S X p) :
    ∃ c, M.vert c = M.vert p.1 ∧ X.1 = τ.cover.cornerFace (c, p.2) := by
  rcases h with rfl | rfl
  · refine ⟨M.σ.symm p.1, ?_, ?_⟩
    · have := M.vert_σ (M.σ.symm p.1)
      rw [Equiv.apply_symm_apply] at this
      exact this.symm
    · show τ.cover.face p = τ.cover.face (τ.cover.σ (M.σ.symm p.1, p.2))
      rw [cover_σ_apply, Equiv.apply_symm_apply]
  · exact ⟨p.1, rfl, (τ.cover.cornerFace_eq p).symm⟩
lemma fs_sameSV_vert {p q : D × ℤ × ℤ} (h : SameSV S p q) : M.vert p.1 = M.vert q.1 :=
  VFCurve.vert_eq_of_cut_vert_eq ((S.cut.vert_eq_iff _ _).2 h.2)
lemma fs_lGap_fst (k : ℤ) :
    (τ.lGap S k).1 = τ.cover.cornerFace (S.outC (sIdx n k), τ.sPos S k) :=
  (τ.cover.cornerFace_eq _).symm
lemma fs_rGap_fst (T : ℤ × ℤ) (k : ℤ) :
    (τ.rGap S T k).1 = τ.cover.cornerFace (S.outC (sIdx n k), τ.sPos S k + T) := rfl
lemma fs_sPos_zero : τ.sPos S 0 = 0 := by
  simp [TorusCoords.sPos]
lemma fs_sPos_succ (k : ℤ) : τ.sPos S (k + 1) = τ.sPos S k + τ.segDisp S (sIdx n k) := by
  have hNpos : (0 : ℤ) < (n : ℤ) + 1 := by omega
  obtain ⟨a, q, ha0, haN, hdec, hka, hkq⟩ : ∃ a q : ℤ, 0 ≤ a ∧ a < (n : ℤ) + 1 ∧
      k = a + q * ((n : ℤ) + 1) ∧ k % ((n : ℤ) + 1) = a ∧ k / ((n : ℤ) + 1) = q :=
    ⟨k % ((n : ℤ) + 1), k / ((n : ℤ) + 1), Int.emod_nonneg _ hNpos.ne',
      Int.emod_lt_of_pos _ hNpos,
      by have := Int.emod_add_mul_ediv k ((n : ℤ) + 1)
         linarith [mul_comm ((n : ℤ) + 1) (k / ((n : ℤ) + 1))], rfl, rfl⟩
  have hidx : sIdx n k = sIdx n (a.toNat : ℤ) := by
    apply Fin.ext
    simp only [sIdx]
    rw [hka, Int.toNat_of_nonneg ha0, Int.emod_eq_of_lt ha0 haN]
  unfold TorusCoords.sPos
  rw [hka, hkq]
  by_cases hlast : a + 1 < (n : ℤ) + 1
  · have e1 : (k + 1) % ((n : ℤ) + 1) = a + 1 := by
      rw [show k + 1 = (a + 1) + q * ((n : ℤ) + 1) by linarith, Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (by omega) hlast]
    have e2 : (k + 1) / ((n : ℤ) + 1) = q := by
      rw [show k + 1 = (a + 1) + q * ((n : ℤ) + 1) by linarith,
        Int.add_mul_ediv_right _ _ hNpos.ne', Int.ediv_eq_zero_of_lt (by omega) hlast, zero_add]
    rw [e1, e2, show (a + 1).toNat = a.toNat + 1 by omega, Finset.sum_range_succ, hidx, add_assoc]
  · have e1 : (k + 1) % ((n : ℤ) + 1) = 0 := by
      rw [show k + 1 = (q + 1) * ((n : ℤ) + 1) by rw [add_mul, one_mul]; linarith,
        Int.mul_emod_left]
    have e2 : (k + 1) / ((n : ℤ) + 1) = q + 1 := by
      rw [show k + 1 = (q + 1) * ((n : ℤ) + 1) by rw [add_mul, one_mul]; linarith,
        Int.mul_ediv_cancel _ hNpos.ne']
    rw [e1, e2, show (0 : ℤ).toNat = 0 from rfl, Finset.sum_range_zero, add_zero, add_smul,
      one_smul, add_assoc, hidx]
    congr 1
    have hat : a.toNat = n := by omega
    rw [hat, ← Finset.sum_range_succ (fun i : ℕ => τ.segDisp S (sIdx n (i : ℤ))) n,
      Finset.sum_range (fun i : ℕ => τ.segDisp S (sIdx n (i : ℤ)))]
    show ∑ i, τ.segDisp S i = _
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    apply Fin.ext
    simp only [sIdx]
    rw [Int.emod_eq_of_lt (by omega) (by have := i.isLt; omega)]
    simp
lemma FsLift.pos_eq_sPos {U : τ.TightSetup} (Λ : U.FsLift S) (hidx : ∀ r, Λ.idx r = sIdx n r) :
    ∀ r, Λ.pos r = τ.sPos S r + Λ.pos 0 := by
  intro r
  induction r using Int.induction_on with
  | zero => rw [fs_sPos_zero, zero_add]
  | succ i ih => rw [Λ.pos_succ, fs_sPos_succ, ih, hidx]; abel
  | pred i ih =>
    have h1 := Λ.pos_succ (-(i : ℤ) - 1)
    have h2 := fs_sPos_succ (τ := τ) (S := S) (-(i : ℤ) - 1)
    rw [sub_add_cancel] at h1 h2
    rw [ih, h2, hidx] at h1
    set x := -(i : ℤ) - 1
    set sg := τ.segDisp S (sIdx n x)
    calc Λ.pos x = (Λ.pos x + sg) - sg := by abel
      _ = (τ.sPos S x + sg + Λ.pos 0) - sg := by rw [h1]
      _ = τ.sPos S x + Λ.pos 0 := by abel
variable (St : τ.TightSetup)
theorem fs_barrier_of_walk (hspan : ∀ v : M.Vertex, ∃ d ∈ St.A, M.vert d = v)
    (Λ : St.FsLift S) (hidx : ∀ r, Λ.idx r = sIdx n r)
    (hHo : ∀ r, St.H (S.outC (Λ.idx r), Λ.pos r) = r + 1)
    (T : ℤ × ℤ) {u v : ℤ} (hvu : v < u) (hlen : u - v < det (τ.cls St.A) (St.Y - T))
    (p : (τ.stripGraph S).Walk (τ.lGap S u) (τ.rGap S T (v - det (τ.cls St.A) T)))
    (hp : (p.length : ℤ) ≤ u - v) :
    ∃ Br : St.FsBarrier S Λ T, Br.u = u ∧ Br.v = v := by
  classical
  set z₀ := Λ.pos 0 with hz₀
  have hpos : ∀ r, Λ.pos r = τ.sPos S r + z₀ := Λ.pos_eq_sPos hidx
  set L := p.length with hL
  have hstep : ∀ t : ℕ, ∃ (z : ℤ × ℤ) (c c' : D), t < L →
      M.vert c = M.vert c' ∧ (p.getVert t).1 = τ.cover.cornerFace (c, z) ∧
        (p.getVert (t + 1)).1 = τ.cover.cornerFace (c', z) := by
    intro t
    by_cases ht : t < L
    · obtain ⟨-, q₁, q₂, hsv, hX, hY⟩ := p.adj_getVert_succ ht
      obtain ⟨c, hc, hcX⟩ := fs_sAt_corner hX
      obtain ⟨c', hc', hcY⟩ := fs_sAt_corner hY
      refine ⟨q₁.2, c, c', fun _ => ⟨?_, hcX, ?_⟩⟩
      · rw [hc, hc', fs_sameSV_vert hsv]
      · rw [hcY, hsv.1]
    · exact ⟨0, S.inC 0, S.inC 0, fun h => absurd h ht⟩
  choose z c c' hzc using hstep
  have hHsh : ∀ (d : D) (x : ℤ × ℤ), St.H (d, x + z₀) = St.H (d, x) + det (τ.cls St.A) z₀ :=
    fun d x => St.H_shift d x z₀
  set c₀ := det (τ.cls St.A) z₀ with hc₀
  have hstart : ∀ (d : D) (x : ℤ × ℤ), (p.getVert 0).1 = τ.cover.cornerFace (d, x) →
      St.H (d, x) = u + 1 - c₀ := by
    intro d x h
    rw [p.getVert_zero, fs_lGap_fst] at h
    have hh := (fs_hs_of_cornerFace St.hG h).H_eq St
    rw [← hh]
    have e := hHo u
    rw [hpos u, hidx u, hHsh] at e
    linarith
  have hend : ∀ (d : D) (x : ℤ × ℤ), (p.getVert L).1 = τ.cover.cornerFace (d, x) →
      St.H (d, x) = v + 1 - c₀ := by
    intro d x h
    rw [hL, p.getVert_length, fs_rGap_fst] at h
    have hh := (fs_hs_of_cornerFace St.hG h).H_eq St
    rw [← hh]
    have e := hHo (v - det (τ.cls St.A) T)
    rw [hpos (v - det (τ.cls St.A) T), hidx (v - det (τ.cls St.A) T), hHsh] at e
    rw [St.H_shift]
    linarith
  have hvert : ∀ t, t < L → St.H (c' t, z t) ≤ St.H (c t, z t) + 1 ∧
      St.H (c t, z t) ≤ St.H (c' t, z t) + 1 := by
    intro t ht
    obtain ⟨o, ho, hov⟩ := hspan (M.vert (c t))
    have h1 := St.H_bound ho hov.symm (z t)
    have h2 := St.H_bound ho (((hzc t ht).1).symm.trans hov.symm) (z t)
    omega
  have hlink : ∀ t, t + 1 < L → FsHs M St.G (c' t) (z t) (c (t + 1)) (z (t + 1)) := by
    intro t ht
    exact fs_hs_of_cornerFace St.hG (((hzc t (by omega)).2.2).symm.trans (hzc (t + 1) ht).2.1)
  have hL1 : 1 ≤ L := by
    by_contra h0
    have h0' : p.length = 0 := by omega
    have hX : (p.getVert L).1 = τ.cover.cornerFace (S.outC (sIdx n u), τ.sPos S u) := by
      rw [hL, h0', p.getVert_zero, fs_lGap_fst]
    have h1 := hstart _ _ (by rw [p.getVert_zero, fs_lGap_fst])
    have h2 := hend _ _ hX
    omega
  have hfwd : ∀ t, t < L → u + 1 - t - c₀ ≤ St.H (c t, z t) := by
    intro t
    induction t with
    | zero => intro _; have := hstart _ _ (hzc 0 (by omega)).2.1; push_cast; omega
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      have h2 := (hvert t (by omega)).2
      have h3 := (hlink t ht).H_eq St
      push_cast at h1 ⊢
      omega
  have hlast : St.H (c' (L - 1), z (L - 1)) = v + 1 - c₀ := by
    apply hend
    have := (hzc (L - 1) (by omega)).2.2
    rw [show L - 1 + 1 = L by omega] at this
    exact this
  have hp' : (L : ℤ) ≤ u - v := hp
  have hLeq : (L : ℤ) = u - v := by
    obtain ⟨L', hL'⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    have h1 := hfwd L' (by omega)
    have h2 := (hvert L' (by omega)).2
    have h3 : St.H (c' L', z L') = v + 1 - c₀ := by
      rw [show L' = L - 1 by omega]; exact hlast
    have h4 : (L : ℤ) = (L' : ℤ) + 1 := by exact_mod_cast hL'
    omega
  have hbwd : ∀ s, s < L → St.H (c (L - 1 - s), z (L - 1 - s)) ≤ v + 2 + s - c₀ ∧
      St.H (c' (L - 1 - s), z (L - 1 - s)) ≤ v + 1 + s - c₀ := by
    intro s
    induction s with
    | zero =>
      intro _
      have h2 := (hvert (L - 1) (by omega)).2
      simp only [Nat.sub_zero, Nat.cast_zero, add_zero]
      exact ⟨by omega, by omega⟩
    | succ s ih =>
      intro hs
      obtain ⟨h1a, h1b⟩ := ih (by omega)
      have h3 := (hlink (L - 1 - (s + 1)) (by omega)).H_eq St
      rw [show L - 1 - (s + 1) + 1 = L - 1 - s by omega] at h3
      have h2 := (hvert (L - 1 - (s + 1)) (by omega)).2
      push_cast
      constructor <;> omega
  have hH : ∀ t, t < L → St.H (c t, z t) = u + 1 - t - c₀ ∧
      St.H (c' t, z t) = u - t - c₀ := by
    intro t ht
    have h1 := hfwd t ht
    have h2 := hbwd (L - 1 - t) (by omega)
    rw [show L - 1 - (L - 1 - t) = t by omega] at h2
    have h3 := (hvert t ht).1
    have h4 := (hvert t ht).2
    have : ((L - 1 - t : ℕ) : ℤ) = (L : ℤ) - 1 - t := by omega
    rw [this] at h2
    constructor <;> omega
  let aO : D → D := fun d => Classical.choose (hspan (M.vert d))
  have haO : ∀ d, aO d ∈ St.A ∧ M.vert (aO d) = M.vert d := fun d =>
    Classical.choose_spec (hspan (M.vert d))
  let ti : ℤ → ℕ := fun r => (u - r).toNat
  have hti : ∀ r, v < r → r ≤ u → ti r < L ∧ ((ti r : ℕ) : ℤ) = u - r := by
    intro r h1 h2
    exact ⟨by simp only [ti]; omega, by simp only [ti]; omega⟩
  refine ⟨{
    u := u
    v := v
    hvu := hvu
    hlen := hlen
    w := fun r => aO (c (ti r))
    wz := fun r => z (ti r) + z₀
    cl := fun r => c' (ti r)
    ch := fun r => c (ti r)
    w_mem := fun r _ _ => (haO _).1
    w_row := fun r h1 h2 => ?_
    cl_vert := fun r h1 h2 => ?_
    ch_vert := fun r h1 h2 => (haO _).2.symm
    ne := fun r h1 h2 => ?_
    link := fun r h1 h2 => ?_
    top := ?_
    bot := ?_ }, rfl, rfl⟩
  ·
    obtain ⟨ht, htv⟩ := hti r h1 h2
    obtain ⟨hA, hB⟩ := hH (ti r) ht
    have b1 := St.H_bound (haO (c (ti r))).1 (haO (c (ti r))).2.symm (z (ti r) + z₀)
    have b2 := St.H_bound (haO (c (ti r))).1
      (((hzc (ti r) ht).1).symm.trans (haO (c (ti r))).2.symm) (z (ti r) + z₀)
    rw [hHsh] at b1 b2
    show St.lev (aO (c (ti r))) (z (ti r) + z₀) = r
    omega
  · obtain ⟨ht, -⟩ := hti r h1 h2
    exact ((hzc (ti r) ht).1.symm).trans (haO _).2.symm
  · obtain ⟨ht, -⟩ := hti r h1 h2
    intro hcc
    obtain ⟨hA, hB⟩ := hH (ti r) ht
    have hcc' : c' (ti r) = c (ti r) := hcc
    rw [hcc'] at hB
    omega
  · obtain ⟨ht, htv⟩ := hti r h1 (by omega)
    obtain ⟨ht', htv'⟩ := hti (r + 1) (by omega) h2
    have e : ti r = ti (r + 1) + 1 := by omega
    have h := hlink (ti (r + 1)) (by omega)
    rw [← e] at h
    exact (h.symm.shift z₀)
  ·
    obtain ⟨ht, htv⟩ := hti u hvu le_rfl
    have e0 : ti u = 0 := by simp only [ti]; omega
    show FsHs M St.G (c (ti u)) (z (ti u) + z₀) (S.inC (Λ.idx (u + 1))) (Λ.pos (u + 1))
    rw [e0]
    have h1 : FsHs M St.G (c 0) (z 0) (S.outC (sIdx n u)) (τ.sPos S u) := by
      have := (hzc 0 (by omega)).2.1
      rw [p.getVert_zero, fs_lGap_fst] at this
      exact fs_hs_of_cornerFace St.hG this.symm
    have h2 := h1.shift z₀
    rw [← hpos u, ← hidx u] at h2
    exact h2.trans (Λ.hs u)
  ·
    obtain ⟨ht, htv⟩ := hti (v + 1) (by omega) (by omega)
    have e0 : ti (v + 1) = L - 1 := by simp only [ti]; omega
    show FsHs M St.G (S.outC (Λ.idx (v - det (τ.cls St.A) T))) (Λ.pos (v - det (τ.cls St.A) T) + T) (c' (ti (v + 1)))
      (z (ti (v + 1)) + z₀)
    rw [e0]
    have h1 := (hzc (L - 1) (by omega)).2.2
    rw [show L - 1 + 1 = L by omega, p.getVert_length, fs_rGap_fst] at h1
    have h2 := (fs_hs_of_cornerFace St.hG h1).shift z₀
    rw [hidx, hpos]
    rw [show τ.sPos S (v - det (τ.cls St.A) T) + z₀ + T = τ.sPos S (v - det (τ.cls St.A) T) + T + z₀ by abel]
    exact h2
end GNW.CMap.TorusCoords.TightSetup
end

-- === MOD 201: GNW.TorusFiveRedBlueLift ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
lemma rbl_sum_ω (τ : M.TorusCoords) : ∑ d, τ.ω d = 0 := by
  have h : ∑ d, τ.ω d = ∑ d, τ.ω (M.α d) := (Equiv.sum_comp M.α _).symm
  simp only [τ.ω_α, Finset.sum_neg_distrib] at h
  ext
  · have := congrArg Prod.fst h
    simp only [Prod.fst_neg] at this
    simp only [Prod.fst_zero]
    linarith
  · have := congrArg Prod.snd h
    simp only [Prod.snd_neg] at this
    simp only [Prod.snd_zero]
    linarith
namespace CylArc
variable (CA : CylArc S)
public structure DPos (τ : M.TorusCoords) where
  P : CA.disc.Vertex → ℤ × ℤ
  hP : ∀ d, τ.ω d = P (CA.disc.head d) - P (CA.disc.vert d)
variable {CA}
namespace DPos
variable {τ : M.TorusCoords} (L : CA.DPos τ)
public def pt (d : D) : D × ℤ × ℤ := (d, L.P (CA.disc.vert d))
lemma pt_fst (d : D) : (L.pt d).1 = d := rfl
lemma P_head (d : D) : L.P (CA.disc.vert (M.α d)) = L.P (CA.disc.vert d) + τ.ω d := by
  have h := L.hP d
  have e : CA.disc.head d = CA.disc.vert (M.α d) := rfl
  rw [e] at h
  rw [h]; abel
lemma cover_α_pt (d : D) : τ.cover.α (L.pt d) = L.pt (M.α d) := by
  rw [τ.cover_α_apply]
  simp only [pt]
  rw [L.P_head]
lemma pt_of_vert {d d' : D} (h : CA.disc.vert d = CA.disc.vert d') : (L.pt d).2 = (L.pt d').2 := by
  simp only [pt, h]
lemma sameSV {d d' : D} (h : CA.disc.vert d = CA.disc.vert d') :
    TorusCoords.SameSV S (L.pt d) (L.pt d') :=
  ⟨L.pt_of_vert h, S.cut.sameCycle_of_splitCorners CA.arc.pairs (VFArc.pairsAtVertices CA.arc)
    ((CA.disc.vert_eq_iff _ _).1 h)⟩
public def shift (w : ℤ × ℤ) : CA.DPos τ where
  P v := L.P v + w
  hP d := by rw [L.hP d]; abel
lemma shift_pt (w : ℤ × ℤ) (d : D) : (L.shift w).pt d = (d, L.P (CA.disc.vert d) + w) := rfl
theorem inStripD_pt (hZ : S.cut.IsSphere) {d₀ : D} (h₀ : τ.InStripD S (L.pt d₀)) (d : D) :
    τ.InStripD S (L.pt d) := by
  have hc := (CA.disc_isSphere hZ).1 d₀ d
  induction hc with
  | refl => exact h₀
  | tail _ hxy ih =>
    rename_i x y _
    rcases hxy with rfl | rfl
    · exact ih.cylReach (TorusCoords.cylReach_of_sameSV (L.sameSV (CA.disc.vert_σ x).symm))
    · have := ih.α
      rwa [L.cover_α_pt] at this
end DPos
theorem exists_dPos (CD : CylDisc CA) (hZ : S.cut.IsSphere) (τ : M.TorusCoords) :
    Nonempty (CA.DPos τ) := by
  classical
  have hF : ∀ F : CA.disc.Face, F ≠ CD.B →
      ∑ d ∈ Finset.univ.filter (fun d => CA.disc.face d = F), τ.ω d = 0 := by
    intro F hFB
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective F
    have hz : CA.disc.face z ≠ CD.B := hFB
    have e : Finset.univ.filter (fun d => CA.disc.face d = CA.disc.face z) =
        Finset.univ.filter (fun d => M.face d = M.face z) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact CD.face z hz w
    show ∑ d ∈ Finset.univ.filter (fun d => CA.disc.face d = CA.disc.face z), τ.ω d = 0
    rw [e]
    exact τ.ω_face (M.face z)
  have hall : ∀ F : CA.disc.Face,
      ∑ d ∈ Finset.univ.filter (fun d => CA.disc.face d = F), τ.ω d = 0 := by
    intro F
    by_cases hFB : F = CD.B
    · subst hFB
      have : Fintype CA.disc.Face := Fintype.ofFinite _
      have h1 := Finset.sum_fiberwise (Finset.univ : Finset D) CA.disc.face τ.ω
      rw [rbl_sum_ω τ, Finset.sum_eq_single CD.B (fun F _ hFne => hF F hFne)
        (fun h => absurd (Finset.mem_univ _) h)] at h1
      exact h1
    · exact hF F hFB
  obtain ⟨P, hP⟩ := (CA.disc_isSphere hZ).exists_vertexPotential₂ τ.ω (fun d => τ.ω_α d) hall
  exact ⟨⟨P, hP⟩⟩
end CylArc
namespace CylDisc
variable {CA : CylArc S} (CD : CylDisc CA)
lemma cutCorner_mem (hS : S.IsSimple) {x : D}
    (hx : (∃ i, x = S.inC i ∨ x = S.outC i) ∨ ∃ k, x = CA.arc.inC k ∨ x = CA.arc.outC k) :
    ∃ j, CD.c j = x := by
  obtain ⟨-, hE2, hE2', -, -⟩ := CD.order hS
  rcases hx with ⟨i, rfl | rfl⟩ | ⟨k, rfl | rfl⟩
  · exact (hE2' i).1
  · exact (hE2' i).2
  · exact (hE2 k).1
  · exact (hE2 k).2
lemma cut_σ_eq (hS : S.IsSimple) {x : D} (hx : ∀ j, CD.c j ≠ x) : S.cut.σ x = M.σ x :=
  VFCurve.cut_σ_of_ne fun i =>
    ⟨fun h => let ⟨j, hj⟩ := CD.cutCorner_mem hS (Or.inl ⟨i, Or.inl h⟩); hx j hj,
     fun h => let ⟨j, hj⟩ := CD.cutCorner_mem hS (Or.inl ⟨i, Or.inr h⟩); hx j hj⟩
lemma disc_σ_eq (hS : S.IsSimple) {x : D} (hx : ∀ j, CD.c j ≠ x) : CA.disc.σ x = M.σ x := by
  have h1 : CA.disc.σ x = S.cut.σ x := VFArc.cut_σ_of_ne (A := CA.arc) fun k =>
    ⟨fun h => let ⟨j, hj⟩ := CD.cutCorner_mem hS (Or.inr ⟨k, Or.inl h⟩); hx j hj,
     fun h => let ⟨j, hj⟩ := CD.cutCorner_mem hS (Or.inr ⟨k, Or.inr h⟩); hx j hj⟩
  rw [h1, CD.cut_σ_eq hS hx]
variable {τ : M.TorusCoords} (L : CA.DPos τ)
lemma sface_pt_φ (hS : S.IsSimple) {x : D} (hx : ∀ j, x ≠ M.α (CD.c j)) :
    τ.sface S (L.pt (CA.disc.φ x)) = τ.sface S (L.pt x) := by
  have hαx : ∀ j, CD.c j ≠ M.α x := fun j h => hx j (by rw [h, M.α_α'])
  have h1 : CA.disc.σ (M.α x) = M.σ (M.α x) := CD.disc_σ_eq hS hαx
  have h2 : S.cut.σ (M.α x) = M.σ (M.α x) := CD.cut_σ_eq hS hαx
  have hφ : CA.disc.φ x = M.φ x := by
    rw [φ_apply, φ_apply]
    exact h1
  have hpt : L.pt (CA.disc.φ x) = τ.cover.φ (L.pt x) := by
    rw [τ.cover_φ_apply]
    simp only [CylArc.DPos.pt]
    rw [hφ]
    congr 1
    have e : CA.disc.vert (M.φ x) = CA.disc.vert (M.α x) := by
      rw [← hφ, φ_apply]
      exact CA.disc.vert_σ _
    rw [e, L.P_head]
  rw [hpt]
  show (τ.cover.face (τ.cover.φ (L.pt x)), S.cut.face (τ.cover.φ (L.pt x)).1) =
    (τ.cover.face (L.pt x), S.cut.face (L.pt x).1)
  rw [τ.cover.face_φ]
  congr 1
  have e : (τ.cover.φ (L.pt x)).1 = S.cut.φ x := by
    rw [τ.cover_φ_apply, φ_apply]
    show M.φ x = S.cut.σ (M.α x)
    rw [h2]; rfl
  rw [e, S.cut.face_φ]
  rfl
lemma sface_pt_firstHitAt (hS : S.IsSimple) {x : D} {j : Fin (CD.m' + 1)} {nn : ℕ}
    (h : CA.disc.FirstHitAt CD.c x j nn) :
    τ.sface S (L.pt (M.α (CD.c j))) = τ.sface S (L.pt x) := by
  obtain ⟨hend, hmin⟩ := h
  have key : ∀ k ≤ nn, τ.sface S (L.pt ((CA.disc.φ ^ k) x)) = τ.sface S (L.pt x) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [pow_succ', Perm.mul_apply, CD.sface_pt_φ L hS (fun j' => hmin k (by omega) j')]
      exact ih (by omega)
  have := key nn le_rfl
  rw [hend] at this
  exact this
public noncomputable def liftD : D ⊕ (Fin (CD.m' + 1) × Bool) → τ.SFace S
  | Sum.inl d => τ.sface S (L.pt d)
  | Sum.inr (i, false) => τ.sface S (L.pt (CA.disc.σ (CD.c (i - 1))))
  | Sum.inr (i, true) => τ.sface S (L.pt (CA.disc.σ (CD.c i)))
lemma liftD_φ (hS : S.IsSimple) (y : D ⊕ (Fin (CD.m' + 1) × Bool)) :
    CD.liftD L ((CA.disc.addApex CD.m' CD.c).φ y) = CD.liftD L y := by
  have hc : Injective CD.c := CA.disc.injective_of_vert_comp CD.hcv
  rcases y with d | ⟨i, _ | _⟩
  · by_cases hd : ∃ i, d = M.α (CD.c i)
    · obtain ⟨i, rfl⟩ := hd
      rw [show M.α (CD.c i) = CA.disc.α (CD.c i) from rfl, addApex_φ_inl_αc CA.disc hc i]
      show τ.sface S (L.pt (CA.disc.σ (CD.c (i - 1)))) = τ.sface S (L.pt (M.α (CD.c i)))
      obtain ⟨nn, hnn⟩ := CD.hseg (i - 1)
      rw [sub_add_cancel] at hnn
      exact (CD.sface_pt_firstHitAt L hS hnn).symm
    · push_neg at hd
      rw [addApex_φ_inl_of CA.disc (fun i h => hd i h)]
      exact CD.sface_pt_φ L hS hd
  · rw [addApex_φ_inr_false CA.disc]
    rfl
  · rw [addApex_φ_inr_true CA.disc hc]
    rfl
public noncomputable def faceLift (hS : S.IsSimple) : (CA.disc.addApex CD.m' CD.c).Face → τ.SFace S :=
  Quotient.lift (CD.liftD L) (fun _ _ hab => TorusCoords.strip_sameCycle_inv (CD.liftD_φ L hS) hab)
lemma faceLift_face (hS : S.IsSimple) (y : D ⊕ (Fin (CD.m' + 1) × Bool)) :
    CD.faceLift L hS ((CA.disc.addApex CD.m' CD.c).face y) = CD.liftD L y := rfl
lemma faceLift_corner (hS : S.IsSimple) (y : D ⊕ (Fin (CD.m' + 1) × Bool))
    (hy : (CA.disc.addApex CD.m' CD.c).vert y ≠ CA.disc.apexVertex CD.m' CD.c) :
    ∃ x : D, (CA.disc.addApex CD.m' CD.c).vert y = CA.disc.apexIncl CD.c (CA.disc.vert x) ∧
      τ.SAt S (CD.faceLift L hS ((CA.disc.addApex CD.m' CD.c).cornerFace y)) (L.pt x) := by
  have hc : Injective CD.c := CA.disc.injective_of_vert_comp CD.hcv
  rcases y with d | ⟨i, _ | _⟩
  · refine ⟨d, addApex_vert_inl CA.disc hc d, Or.inr ?_⟩
    rw [cornerFace_eq, addApex_α_inl, faceLift_face]
    show τ.sface S (L.pt (M.α d)) = τ.sface S (τ.cover.α (L.pt d))
    rw [L.cover_α_pt]
  · refine ⟨CA.disc.σ (CD.c i), ?_, Or.inl ?_⟩
    · rw [addApex_vert_inr_false CA.disc hc, addApex_vert_inl CA.disc hc, CA.disc.vert_σ]
    · rw [cornerFace, addApex_σ_inr_false CA.disc hc, faceLift_face]
      rfl
  · exact absurd (addApex_vert_inr_true CA.disc i) hy
theorem faceLift_adj (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    {F F' : (CA.disc.addApex CD.m' CD.c).Face} (h : (CD.K hMs hZ).faceGraph.Adj F F') :
    CD.faceLift L hS F = CD.faceLift L hS F' ∨
      (τ.stripGraph S).Adj (CD.faceLift L hS F) (CD.faceLift L hS F') := by
  have hc : Injective CD.c := CA.disc.injective_of_vert_comp CD.hcv
  obtain ⟨-, c₁, c₂, hv, hω, rfl, rfl⟩ := h
  have hω₁ : (CA.disc.addApex CD.m' CD.c).vert c₁ ≠ CA.disc.apexVertex CD.m' CD.c := hω
  have hω₂ : (CA.disc.addApex CD.m' CD.c).vert c₂ ≠ CA.disc.apexVertex CD.m' CD.c := by
    rw [← hv]; exact hω
  obtain ⟨x₁, hx₁, hX₁⟩ := CD.faceLift_corner L hS c₁ hω₁
  obtain ⟨x₂, hx₂, hX₂⟩ := CD.faceLift_corner L hS c₂ hω₂
  have hxx : CA.disc.vert x₁ = CA.disc.vert x₂ :=
    CA.disc.apexIncl_injective hc (hx₁.symm.trans (hv.trans hx₂))
  by_cases heq : CD.faceLift L hS ((CA.disc.addApex CD.m' CD.c).cornerFace c₁) =
      CD.faceLift L hS ((CA.disc.addApex CD.m' CD.c).cornerFace c₂)
  · exact Or.inl heq
  · exact Or.inr ⟨heq, L.pt x₁, L.pt x₂, L.sameSV hxx, hX₁, hX₂⟩
theorem exists_strip_walk (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    {F F' : (CA.disc.addApex CD.m' CD.c).Face} (w : (CD.K hMs hZ).faceGraph.Walk F F') :
    ∃ w' : (τ.stripGraph S).Walk (CD.faceLift L hS F) (CD.faceLift L hS F'),
      w'.length ≤ w.length := by
  induction w with
  | nil => exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
  | cons hadj _ ih =>
    obtain ⟨w', hw'⟩ := ih
    rcases CD.faceLift_adj L hS hMs hZ hadj with heq | hadj'
    · refine ⟨w'.copy heq.symm rfl, ?_⟩
      rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_cons]
      omega
    · refine ⟨SimpleGraph.Walk.cons hadj' w', ?_⟩
      rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons]
      omega
theorem exists_strip_walk_faceDist (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    (F F' : (CA.disc.addApex CD.m' CD.c).Face) :
    ∃ w' : (τ.stripGraph S).Walk (CD.faceLift L hS F) (CD.faceLift L hS F'),
      w'.length ≤ (CD.K hMs hZ).faceDist F F' := by
  obtain ⟨w, hw⟩ := (CD.K hMs hZ).faceGraph_connected.exists_walk_length_eq_dist F F'
  obtain ⟨w', hw'⟩ := CD.exists_strip_walk L hS hMs hZ w
  exact ⟨w', hw'.trans (le_of_eq hw)⟩
theorem faceLift_gap (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    (j : Fin (CD.m' + 1)) :
    CD.faceLift L hS ((CD.K hMs hZ).gap j) = τ.sface S (L.pt (CA.disc.σ (CD.c (-j - 1)))) := by
  show CD.faceLift L hS ((CA.disc.addApex CD.m' CD.c).cornerFace
    ((CA.disc.apexDisc (CA.disc_isSimple hMs) (CA.disc_isSphere hZ) CD.hcv CD.hB CD.hseg).tDart j)) = _
  rw [apexDisc_cornerFace_tDart, faceLift_face]
  rfl
theorem faceLift_gap' (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    (j : Fin (CD.m' + 1)) :
    CD.faceLift L hS ((CD.K hMs hZ).gap j) = τ.sface S (τ.cover.α (L.pt (CD.c (-j)))) := by
  have hc : Injective CD.c := CA.disc.injective_of_vert_comp CD.hcv
  have e1 : (CD.K hMs hZ).gap j = (CA.disc.addApex CD.m' CD.c).face (Sum.inr (-j - 1, true)) :=
    apexDisc_cornerFace_tDart CA.disc (CA.disc_isSimple hMs) (CA.disc_isSphere hZ) CD.hcv CD.hB
      CD.hseg j
  have e2 : (CA.disc.addApex CD.m' CD.c).face (Sum.inr (-j - 1, true)) =
      (CA.disc.addApex CD.m' CD.c).face (Sum.inl (M.α (CD.c (-j)))) := by
    have h1 := (CA.disc.addApex CD.m' CD.c).face_φ (Sum.inr (-j, false))
    rw [addApex_φ_inr_false CA.disc] at h1
    have h2 := (CA.disc.addApex CD.m' CD.c).face_φ (Sum.inl (M.α (CD.c (-j))))
    rw [show M.α (CD.c (-j)) = CA.disc.α (CD.c (-j)) from rfl, addApex_φ_inl_αc CA.disc hc] at h2
    rw [h1]
    exact h2
  rw [e1, e2, faceLift_face]
  show τ.sface S (L.pt (M.α (CD.c (-j)))) = _
  rw [L.cover_α_pt]
end CylDisc
end GNW.CMap
end

-- === MOD 202: GNW.TorusFiveRedBlueCyl ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
section CylPot
variable {τ : M.TorusCoords}
theorem rbc_cylPot (hZ : S.cut.IsSphere) (hτ : τ.IsGood) (hS : S.IsSimple)
    {A B : Finset D} (hA : M.IsFamily A) (hB : M.IsFamily B)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hSB : det (τ.cls B) (τ.curveCls S) = det (τ.cls A) (τ.curveCls S))
    {d : ℤ} (hd : τ.cls A - τ.cls B = d • τ.curveCls S) :
    ∃ g : S.cut.Face → ℤ,
      (∀ x, g (S.cut.cornerFace (S.cut.σ x)) =
        g (S.cut.cornerFace x) + (M.flow A (S.cut.σ x) - M.flow B (S.cut.σ x))) ∧
      g S.hOut - g S.hIn = d := by
  classical
  have hSNB : ((n + 1 : ℕ) : ℤ) = det (τ.cls B) (τ.curveCls S) := hSN.trans hSB.symm
  obtain ⟨nAB, hnAB⟩ : ∃ nAB : D → ℤ, ∀ x, nAB x = ind A x - ind B x := ⟨_, fun _ => rfl⟩
  have hflowAB : ∀ x, M.flowN nAB x = M.flow A x - M.flow B x := by
    intro x
    simp only [CMap.flowN, hnAB, CMap.flow, CMap.ind]
    ring
  have hbal : S.cut.BalancedN nAB := by
    intro v
    obtain ⟨d0, rfl⟩ := S.cut.vert_surjective v
    have hF : ∀ x, S.cut.flowN nAB x = M.flow A x - M.flow B x := fun x => hflowAB x
    simp only [hF, Finset.sum_sub_distrib]
    by_cases hv : ∃ i, M.vert d0 = S.vertex i
    · obtain ⟨i, hi⟩ := hv
      have hsA := hb_sum_sector hτ hA hSN i
      have hsB := hb_sum_sector hτ hB hSNB i
      have hvA := hb_sum_vertex hA (S.vertex i)
      have hvB := hb_sum_vertex hB (S.vertex i)
      by_cases hs : d0 ∈ S.sector i
      · have e : Finset.univ.filter (fun x => S.cut.vert x = S.cut.vert d0) = S.sector i := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [(VFCurve.cut_vert_eq_outC_iff hS i d0).2 hs]
          exact VFCurve.cut_vert_eq_outC_iff hS i x
        rw [e, hsA, hsB, sub_self]
      · have e : Finset.univ.filter (fun x => S.cut.vert x = S.cut.vert d0) =
            (Finset.univ.filter fun x => M.vert x = S.vertex i).filter
              (fun x => x ∉ S.sector i) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [(VFCurve.cut_vert_eq_inC_iff hS i d0).2 ⟨hi, hs⟩]
          exact VFCurve.cut_vert_eq_inC_iff hS i x
        have hsec : (Finset.univ.filter fun x => M.vert x = S.vertex i).filter
            (fun x => x ∈ S.sector i) = S.sector i := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨VFCurve.mem_sector_vert h, h⟩⟩
        have hsplit : ∀ C : Finset D,
            ∑ x ∈ (Finset.univ.filter fun x => M.vert x = S.vertex i).filter
              (fun x => x ∉ S.sector i), M.flow C x =
            ∑ x ∈ Finset.univ.filter (fun x => M.vert x = S.vertex i), M.flow C x -
              ∑ x ∈ S.sector i, M.flow C x := by
          intro C
          rw [← Finset.sum_filter_add_sum_filter_not
            (Finset.univ.filter fun x => M.vert x = S.vertex i) (fun x => x ∈ S.sector i), hsec]
          ring
        rw [e, hsplit, hsplit, hvA, hvB, hsA, hsB]
        ring
    · push_neg at hv
      have e : Finset.univ.filter (fun x => S.cut.vert x = S.cut.vert d0) =
          Finset.univ.filter (fun x => M.vert x = M.vert d0) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [eq_comm, VFCurve.cut_vert_eq_iff_of_not hv x, eq_comm]
      rw [e, hb_sum_vertex hA, hb_sum_vertex hB, sub_self]
  obtain ⟨g, hg⟩ := S.cut.exists_facePot_of_sphere hZ hbal
  have hg2 : ∀ x, g (S.cut.face (M.α x)) = g (S.cut.face x) + M.flowN nAB x :=
    (facePot_iff g (S.cut.flowN nAB)).1 hg
  refine ⟨g, fun x => (hg x).trans (congrArg (g (S.cut.cornerFace x) + ·) (hflowAB (S.cut.σ x))), ?_⟩
  have hpair := VFCurve.pairN_eq_of_cut_pot S τ hS nAB g hg2
  have hpAB : τ.pairN nAB = τ.cls A - τ.cls B := by
    rw [τ.cls_eq_pairN, τ.cls_eq_pairN]
    unfold TorusCoords.pairN
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [hnAB, sub_smul]
  rw [hpAB, hd] at hpair
  have hC : τ.curveCls S ≠ 0 := by
    intro h
    rw [h] at hSN
    simp only [det, Prod.snd_zero, Prod.fst_zero, mul_zero, sub_zero] at hSN
    omega
  have h0 : (d - (g (S.cut.cornerFace (S.outC 0)) - g (S.cut.cornerFace (S.inC 0)))) •
      τ.curveCls S = 0 := by
    rw [sub_smul, hpair, sub_self]
  rcases smul_eq_zero.1 h0 with h | h
  · show g (S.cut.cornerFace (S.outC 0)) - g (S.cut.cornerFace (S.inC 0)) = d
    linarith
  · exact absurd h hC
theorem rbc_bL (hZ : S.cut.IsSphere) (hτ : τ.IsGood) (hS : S.IsSimple)
    {A B : Finset D} (hA : M.IsFamily A) (hB : M.IsFamily B)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hSB : det (τ.cls B) (τ.curveCls S) = det (τ.cls A) (τ.curveCls S))
    {d : ℤ} (hd : τ.cls A - τ.cls B = d • τ.curveCls S) (hd0 : 0 < d)
    (CA : CylArc S) (hpos : CA.APos A) : CA.bL = S.hIn := by
  have hSNB : ((n + 1 : ℕ) : ℤ) = det (τ.cls B) (τ.curveCls S) := hSN.trans hSB.symm
  obtain ⟨g, hgc, hgd⟩ := rbc_cylPot hZ hτ hS hA hB hSN hSB hd
  have hmono : ∀ k : Fin (CA.m + 1),
      g (S.cut.cornerFace (CA.arc.inC 0)) ≤ g (S.cut.cornerFace (CA.arc.outC k)) := by
    intro k
    induction k using Fin.induction with
    | zero => exact hb_arc_step hτ hS CA hA hB hSN hSNB hpos g hgc 0
    | succ i ih =>
      have h2 := hb_arc_step hτ hS CA hA hB hSN hSNB hpos g hgc i.succ
      rw [← CA.arc.same_face i] at h2
      linarith
  have hLR : g CA.bL ≤ g CA.bR := by
    have h := hmono (Fin.last CA.m)
    rwa [CA.arc.start, CA.arc.stop] at h
  rcases CA.holes with ⟨hL, hR⟩ | ⟨hL, -⟩
  · exfalso
    rw [hL, hR] at hLR
    linarith
  · exact hL
end CylPot
namespace TorusCoords
variable {τ : M.TorusCoords}
lemma rbc_face_σ {C : Finset D} {ψ : τ.cover.Face → ℤ} (hC : τ.IsHeight C ψ) (w : D) (z : ℤ × ℤ) :
    ψ (τ.cover.face (M.σ w, z)) = ψ (τ.cover.face (w, z)) + M.flow C w := by
  have h := hC.rot (M.σ.symm w, z)
  simp only [Equiv.apply_symm_apply] at h
  have e1 : τ.cover.cornerFace (w, z) = τ.cover.face (M.σ w, z) := rfl
  have e2 : τ.cover.cornerFace (M.σ.symm w, z) = τ.cover.face (w, z) := by
    show τ.cover.face (τ.cover.σ (M.σ.symm w, z)) = _
    rw [cover_σ_apply, Equiv.apply_symm_apply]
  rw [e1, e2] at h
  exact h
lemma rbc_face_α {C : Finset D} {ψ : τ.cover.Face → ℤ} (hC : τ.IsHeight C ψ) (p : D × ℤ × ℤ) :
    ψ (τ.cover.face (τ.cover.α p)) = ψ (τ.cover.face p) + M.flow C p.1 := by
  rw [← τ.cover.cornerFace_eq]
  show ψ (τ.cover.face (τ.cover.σ p)) = _
  rw [cover_σ_apply]
  exact rbc_face_σ hC p.1 p.2
lemma rbc_sector {C : Finset D} {ψ : τ.cover.Face → ℤ} (hC : τ.IsHeight C ψ)
    (hpos : PosCross S C) (i : Fin (n + 1)) (z : ℤ × ℤ) :
    ψ (τ.cover.face (M.σ (S.outC i), z)) = ψ (τ.cover.face (M.σ (S.inC i), z)) + 1 := by
  rw [← S.pow_sectorLen i]
  have hP : ψ (τ.cover.cornerFace ((M.σ ^ S.sectorLen i) (S.inC i), z)) =
      ψ (τ.cover.cornerFace (S.inC i, z)) +
      ∑ j ∈ Finset.range (S.sectorLen i), M.flow C ((M.σ ^ (j + 1)) (S.inC i)) :=
    potential_pow' (π := M.σ) (G := fun c => ψ (τ.cover.cornerFace (c, z)))
      (h := M.flow C) (fun c => hC.rot (c, z)) _ _
  rw [← S.sum_sector (M.flow C) i, hpos i] at hP
  exact hP
variable {A B : Finset D} {ψA ψB : τ.cover.Face → ℤ} {g : S.cut.Face → ℤ}
public def rbcG (ψA ψB : τ.cover.Face → ℤ) (g : S.cut.Face → ℤ) (p : D × ℤ × ℤ) : ℤ :=
  ψA (τ.cover.face p) - ψB (τ.cover.face p) - g (S.cut.face p.1)
lemma rbcG_α (hA : τ.IsHeight A ψA) (hB : τ.IsHeight B ψB)
    (hg : ∀ x, g (S.cut.cornerFace (S.cut.σ x)) =
      g (S.cut.cornerFace x) + (M.flow A (S.cut.σ x) - M.flow B (S.cut.σ x)))
    (p : D × ℤ × ℤ) : rbcG (S := S) ψA ψB g (τ.cover.α p) = rbcG (S := S) ψA ψB g p := by
  have hg2 : ∀ x, g (S.cut.face (M.α x)) = g (S.cut.face x) + (M.flow A x - M.flow B x) :=
    (facePot_iff g (fun x => M.flow A x - M.flow B x)).1 hg
  unfold rbcG
  rw [rbc_face_α hA, rbc_face_α hB, cover_α_apply, hg2]
  ring
lemma rbcG_σ (hS : S.IsSimple) (hA : τ.IsHeight A ψA) (hB : τ.IsHeight B ψB)
    (hpA : PosCross S A) (hpB : PosCross S B)
    (hg : ∀ x, g (S.cut.cornerFace (S.cut.σ x)) =
      g (S.cut.cornerFace x) + (M.flow A (S.cut.σ x) - M.flow B (S.cut.σ x)))
    (x : D) (z : ℤ × ℤ) :
    rbcG (S := S) ψA ψB g (S.cut.σ x, z) = rbcG (S := S) ψA ψB g (x, z) := by
  have hg' : ∀ w, g (S.cut.face (S.cut.σ w)) = g (S.cut.face w) + (M.flow A w - M.flow B w) := by
    intro w
    have h := hg (S.cut.σ.symm w)
    rw [Equiv.apply_symm_apply] at h
    have e1 : S.cut.cornerFace w = S.cut.face (S.cut.σ w) := rfl
    have e2 : S.cut.cornerFace (S.cut.σ.symm w) = S.cut.face w := by
      show S.cut.face (S.cut.σ (S.cut.σ.symm w)) = _
      rw [Equiv.apply_symm_apply]
    rw [e1, e2] at h
    exact h
  unfold rbcG
  rw [hg']
  by_cases hx : ∃ i, x = S.inC i ∨ x = S.outC i
  · obtain ⟨i, rfl | rfl⟩ := hx
    · rw [VFCurve.cut_σ_inC hS]
      have hAs := rbc_sector hA hpA i z
      have hBs := rbc_sector hB hpB i z
      have hA1 := rbc_face_σ hA (S.inC i) z
      have hB1 := rbc_face_σ hB (S.inC i) z
      show ψA (τ.cover.face (M.σ (S.outC i), z)) - ψB (τ.cover.face (M.σ (S.outC i), z)) -
        (g (S.cut.face (S.inC i)) + (M.flow A (S.inC i) - M.flow B (S.inC i))) =
        ψA (τ.cover.face (S.inC i, z)) - ψB (τ.cover.face (S.inC i, z)) - g (S.cut.face (S.inC i))
      linarith
    · rw [VFCurve.cut_σ_outC hS]
      have hAs := rbc_sector hA hpA i z
      have hBs := rbc_sector hB hpB i z
      have hA1 := rbc_face_σ hA (S.outC i) z
      have hB1 := rbc_face_σ hB (S.outC i) z
      show ψA (τ.cover.face (M.σ (S.inC i), z)) - ψB (τ.cover.face (M.σ (S.inC i), z)) -
        (g (S.cut.face (S.outC i)) + (M.flow A (S.outC i) - M.flow B (S.outC i))) =
        ψA (τ.cover.face (S.outC i, z)) - ψB (τ.cover.face (S.outC i, z)) - g (S.cut.face (S.outC i))
      linarith
  · push_neg at hx
    rw [VFCurve.cut_σ_of_ne (fun i => hx i)]
    have hA1 := rbc_face_σ hA x z
    have hB1 := rbc_face_σ hB x z
    show ψA (τ.cover.face (M.σ x, z)) - ψB (τ.cover.face (M.σ x, z)) -
      (g (S.cut.face x) + (M.flow A x - M.flow B x)) =
      ψA (τ.cover.face (x, z)) - ψB (τ.cover.face (x, z)) - g (S.cut.face x)
    linarith
theorem rbcG_cylReach (hS : S.IsSimple) (hA : τ.IsHeight A ψA) (hB : τ.IsHeight B ψB)
    (hpA : PosCross S A) (hpB : PosCross S B)
    (hg : ∀ x, g (S.cut.cornerFace (S.cut.σ x)) =
      g (S.cut.cornerFace x) + (M.flow A (S.cut.σ x) - M.flow B (S.cut.σ x)))
    {p q : D × ℤ × ℤ} (h : τ.CylReach S p q) :
    rbcG (S := S) ψA ψB g q = rbcG (S := S) ψA ψB g p := by
  induction h with
  | refl => rfl
  | tail _ hst ih =>
    rename_i y w _
    rcases hst with rfl | rfl
    · rw [rbcG_σ hS hA hB hpA hpB hg]; exact ih
    · rw [rbcG_α hA hB hg]; exact ih
end TorusCoords
end GNW.CMap
end

-- === MOD 203: GNW.TorusFiveRedBlueAlign ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
namespace TorusCoords
variable {τ : M.TorusCoords}
lemma rba_sIdx_add_mul (k t : ℤ) : sIdx n (k + t * (n + 1)) = sIdx n k := by
  apply Fin.ext
  have h1 := sIdx_val n (k + t * (n + 1))
  have h2 := sIdx_val n k
  rw [Int.add_mul_emod_self_right] at h1
  exact_mod_cast h1.trans h2.symm
lemma rba_sIdx_fin (q : Fin (n + 1)) : sIdx n (q.val : ℤ) = q := by
  apply Fin.ext
  have h1 := sIdx_val n (q.val : ℤ)
  rw [Int.emod_eq_of_lt (by positivity) (by have := q.isLt; omega)] at h1
  exact_mod_cast h1
lemma rba_sPos_add_mul (k t : ℤ) :
    τ.sPos S (k + t * (n + 1)) = τ.sPos S k + t • τ.curveCls S := by
  unfold sPos
  have hN : ((n : ℤ) + 1) ≠ 0 := by omega
  rw [Int.add_mul_emod_self_right, Int.add_mul_ediv_right _ _ hN, add_smul]
  abel
lemma rba_lGap_of_pos (k t : ℤ) :
    τ.sface S (τ.cover.α (S.outC (sIdx n k), τ.sPos S k + t • τ.curveCls S)) =
      τ.lGap S (k + t * (n + 1)) := by
  unfold lGap
  rw [rba_sIdx_add_mul, rba_sPos_add_mul]
lemma rba_rGap_inC (hS : S.IsSimple) (T : ℤ × ℤ) (k : ℤ) :
    τ.sface S (τ.cover.α (S.inC (sIdx n (k + 1)), τ.sPos S (k + 1) + T)) = τ.rGap S T k := by
  refine Prod.ext ?_ ?_
  · rw [rGap_fst, lGap_fst_eq, shiftFace_face]
    show τ.cover.face (τ.cover.α (S.inC (sIdx n (k + 1)), τ.sPos S (k + 1) + T)) = _
    rw [← τ.cover.cornerFace_eq]
    rfl
  · rw [rGap_snd hS]
    show S.cut.face (M.α (S.inC (sIdx n (k + 1)))) = S.cut.cornerFace (S.inC 0)
    rw [← VFCurve.cut_cornerFace_inC hS (sIdx n (k + 1)) 0]
    exact (S.cut.cornerFace_eq _).symm
lemma rba_rGap_shift (T : ℤ × ℤ) (k t : ℤ) :
    τ.rGap S (T + t • τ.curveCls S) k = τ.rGap S T (k + t * (n + 1)) := by
  unfold rGap
  rw [rba_sIdx_add_mul, rba_sPos_add_mul,
    show τ.sPos S k + (T + t • τ.curveCls S) = τ.sPos S k + t • τ.curveCls S + T by abel]
lemma rba_height_lGap {C : Finset D} {ψ : τ.cover.Face → ℤ} (hC : τ.IsHeight C ψ)
    (hS : S.IsSimple) (hpos : PosCross S C) (k : ℤ) :
    ψ (τ.lGap S k).1 = ψ (τ.lGap S 0).1 + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [hC.lGap_succ hS hpos, ih]; ring
  | pred k ih =>
    have h := hC.lGap_succ hS hpos (-(k : ℤ) - 1)
    rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring, ih] at h
    linarith
lemma rba_decomp {T Γ : ℤ × ℤ} (h : det T Γ = 1) (X : ℤ × ℤ) :
    X = det X Γ • T + det T X • Γ := by
  unfold det at h ⊢
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linear_combination (-X.1) * h
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; linear_combination (-X.2) * h
end TorusCoords
public def copyVal (Kk e1 j : ℕ) : ℤ :=
  if j < Kk then 1 else if j < Kk + e1 then 0 else if j < 2 * Kk + e1 then -1 else 0
namespace CylDisc
variable {CA : CylArc S} (CD : CylDisc CA)
lemma hHL {d : D} (hs : CA.Split d) (hH : CA.High d) (hL : CA.Low d) : False := by
  rcases hs with ⟨i, hi⟩ | ⟨k, hk⟩
  · exact hL.1 i hi (hH.1 i hi)
  · exact hL.2 k hk (hH.2 k hk)
theorem copy_flow {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A)
    (j : Fin (CD.m' + 1)) :
    ∑ y ∈ Finset.univ.filter (fun y => CA.disc.vert y = CA.disc.vert (CD.c (-j))), M.flow A y =
      copyVal CD.Kk CD.e1 j.val := by
  classical
  have hsplit : CA.Split (CD.c (-j)) := CD.term_split _
  obtain ⟨dp, hdpA, hdpv⟩ : ∃ dp ∈ A, M.vert dp = M.vert (CD.c (-j)) := by
    rcases hsplit with ⟨i, hi⟩ | ⟨k, hk⟩
    · obtain ⟨⟨d, hdA, hds⟩, -, -⟩ := TorusCoords.tight_local hτ hA S hSN i
      exact ⟨d, hdA, (VFCurve.mem_sector_vert hds).trans hi.symm⟩
    · have hvk : M.vert (CD.c (-j)) = M.vert (CA.arc.inC k) := VFCurve.vert_eq_of_cut_vert_eq hk
      by_cases hS0 : ∃ i, M.vert (CA.arc.inC k) = S.vertex i
      · obtain ⟨i, hi⟩ := hS0
        obtain ⟨⟨d, hdA, hds⟩, -, -⟩ := TorusCoords.tight_local hτ hA S hSN i
        exact ⟨d, hdA, (VFCurve.mem_sector_vert hds).trans (hi.symm.trans hvk.symm)⟩
      · push_neg at hS0
        obtain ⟨d, hdA, hdv⟩ := hpos.2.2 k hS0
        exact ⟨d, hdA, VFCurve.vert_eq_of_cut_vert_eq (hdv.trans hk.symm)⟩
  obtain ⟨e, heA, hev⟩ : ∃ e ∈ A, M.head e = M.vert (CD.c (-j)) :=
    (hA.exists_head_iff _).2 ⟨dp, hdpA, hdpv⟩
  have hHdp : CA.High dp :=
    ⟨fun i hi => (TorusCoords.tight_local hτ hA S hSN i).2.1 dp hdpA hi,
     fun k hk => hpos.1 k dp hdpA hk⟩
  have hLe : CA.Low (M.α e) :=
    ⟨fun i hi => (TorusCoords.tight_local hτ hA S hSN i).2.2 e heA hi,
     fun k hk => hpos.2.1 k e heA hk⟩
  have hsdp : CA.Split dp := (CA.split_iff_of_vert_eq hdpv).2 hsplit
  have hse : CA.Split (M.α e) := (CA.split_iff_of_vert_eq hev).2 hsplit
  have hflow : ∀ y ∈ Finset.univ.filter (fun y => CA.disc.vert y = CA.disc.vert (CD.c (-j))),
      M.flow A y = (if y = dp then 1 else 0) - (if y = M.α e then 1 else 0) := by
    intro y hy
    have hyv : M.vert y = M.vert (CD.c (-j)) :=
      CA.vert_eq_of_disc_vert_eq (Finset.mem_filter.1 hy).2
    unfold CMap.flow
    congr 1
    · by_cases h : y = dp
      · rw [if_pos (h ▸ hdpA), if_pos h]
      · rw [if_neg h, if_neg]
        intro hyA
        exact h (hA.out_unique hyA hdpA (hyv.trans hdpv.symm))
    · by_cases h : y = M.α e
      · rw [if_pos (by rw [h, M.α_α']; exact heA), if_pos h]
      · rw [if_neg h, if_neg]
        intro hyA
        apply h
        have := hA.in_unique hyA heA (by
          show M.vert (M.α (M.α y)) = M.head e
          rw [M.α_α', hyv, hev])
        rw [← this, M.α_α']
  rw [Finset.sum_congr rfl hflow, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  unfold copyVal
  by_cases h1 : j.val < CD.Kk
  · rw [if_pos h1, if_pos (CD.high_all j h1 dp hdpv hHdp), if_neg]
    · norm_num
    · intro hin
      exact hHL hse (CD.high j h1 _ hin) hLe
  rw [if_neg h1]
  by_cases h2 : j.val < CD.Kk + CD.e1
  · rw [if_pos h2, if_neg, if_neg]
    · norm_num
    · intro hin
      exact (CD.mixed j (Or.inl ⟨by omega, h2⟩) _ hin).2 hLe
    · intro hin
      exact (CD.mixed j (Or.inl ⟨by omega, h2⟩) _ hin).1 hHdp
  rw [if_neg h2]
  by_cases h3 : j.val < 2 * CD.Kk + CD.e1
  · rw [if_pos h3, if_neg, if_pos (CD.low_all j (by omega) h3 (M.α e) hev hLe)]
    · norm_num
    · intro hin
      exact hHL hsdp hHdp (CD.low j (by omega) h3 _ hin)
  · rw [if_neg h3, if_neg, if_neg]
    · norm_num
    · intro hin
      exact (CD.mixed j (Or.inr (by omega)) _ hin).2 hLe
    · intro hin
      exact (CD.mixed j (Or.inr (by omega)) _ hin).1 hHdp
variable {τ : M.TorusCoords}
lemma sum_copy_σ (j : Fin (CD.m' + 1)) (f : D → ℤ) :
    ∑ y ∈ Finset.univ.filter (fun y => CA.disc.vert y = CA.disc.vert (CD.c (-j))), f (CA.disc.σ y) =
      ∑ y ∈ Finset.univ.filter (fun y => CA.disc.vert y = CA.disc.vert (CD.c (-j))), f y := by
  refine Finset.sum_nbij' (CA.disc.σ) (CA.disc.σ.symm) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rw [CA.disc.vert_σ]; exact ha
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    have := CA.disc.vert_σ (CA.disc.σ.symm a)
    rw [Equiv.apply_symm_apply] at this
    rw [← this]; exact ha
  · intro a _; simp
  · intro a _; simp
theorem height_step (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere) {A : Finset D}
    {ψ : τ.cover.Face → ℤ} (hψ : τ.IsHeight A ψ) (L : CA.DPos τ) (j : Fin (CD.m' + 1)) :
    ψ (CD.faceLift L hS ((CD.K hMs hZ).gap j)).1 =
      ψ (CD.faceLift L hS ((CD.K hMs hZ).gap (j - 1 : Fin (CD.m' + 1)))).1 +
        ∑ y ∈ Finset.univ.filter (fun y => CA.disc.vert y = CA.disc.vert (CD.c (-j))),
          M.flow A y := by
  classical
  have hcv := CD.hcv
  rw [CD.faceLift_gap' L hS hMs hZ j, CD.faceLift_gap L hS hMs hZ (j - 1),
    show -(j - 1) - 1 = -j by rw [neg_sub, sub_sub_cancel_left]]
  set z := L.P (CA.disc.vert (CD.c (-j))) with hz
  set x₀ := CA.disc.σ (CD.c (-j)) with hx₀
  have hpt0 : L.pt x₀ = (x₀, z) := by
    show (x₀, L.P (CA.disc.vert x₀)) = (x₀, z)
    rw [hx₀, CA.disc.vert_σ]
  have hptc : L.pt (CD.c (-j)) = (CD.c (-j), z) := rfl
  rw [hpt0, hptc]
  show ψ (τ.cover.face (τ.cover.α (CD.c (-j), z))) = ψ (τ.cover.face (x₀, z)) + _
  rw [← τ.cover.cornerFace_eq]
  set H : D → ℤ := fun y => ψ (τ.cover.cornerFace (y, z)) with hH
  have hHσ : ∀ y, H (M.σ y) = H y + M.flow A (M.σ y) := fun y => hψ.rot (y, z)
  set C := Finset.univ.filter (fun y => CA.disc.vert y = CA.disc.vert (CD.c (-j))) with hC
  have hcC : CD.c (-j) ∈ C := by simp [hC]
  have hterm : ∀ y ∈ C, y ≠ CD.c (-j) →
      H (CA.disc.σ y) - H y - M.flow A (CA.disc.σ y) = 0 := by
    intro y hy hne
    have hnot : ∀ i, CD.c i ≠ y := by
      intro i hi
      apply hne
      have h1 : CA.disc.vert (CD.c i) = CA.disc.vert (CD.c (-j)) := by
        rw [hi]; exact (Finset.mem_filter.1 hy).2
      have := hcv h1
      rw [← hi, this]
    rw [CD.disc_σ_eq hS hnot, hHσ]
    ring
  have hsum := Finset.sum_eq_single_of_mem (CD.c (-j)) hcC hterm
  have e1 : ∑ y ∈ C, (H (CA.disc.σ y) - H y - M.flow A (CA.disc.σ y)) =
      -∑ y ∈ C, M.flow A y := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, CD.sum_copy_σ j H, CD.sum_copy_σ j]
    ring
  rw [e1] at hsum
  have hx0 : H x₀ = ψ (τ.cover.face (x₀, z)) + M.flow A x₀ := by
    show ψ (τ.cover.face (τ.cover.σ (x₀, z))) = _
    rw [TorusCoords.cover_σ_apply]
    exact TorusCoords.rbc_face_σ hψ x₀ z
  show H (CD.c (-j)) = _
  rw [← hx₀] at hsum
  linarith
lemma stripVal_step {Kk e1 e2 m' : ℕ} (hn : m' + 1 = 2 * Kk + e1 + e2) (he1 : e1 ≤ 1)
    (he2 : e2 ≤ 1) (_hK : 1 ≤ Kk) {t : ℕ} (ht : t + 1 ≤ m') :
    stripVal Kk e1 (t + 1) = stripVal Kk e1 t + copyVal Kk e1 (t + 1) := by
  unfold stripVal copyVal
  split_ifs <;> push_cast <;> omega
theorem height_gap {τ : M.TorusCoords} (hτ : τ.IsGood) (hS : S.IsSimple) (hMs : M.IsSimple)
    (hZ : S.cut.IsSphere) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A)
    {ψ : τ.cover.Face → ℤ} (hψ : τ.IsHeight A ψ) (L : CA.DPos τ) :
    ∃ κ : ℤ, ∀ j : Fin (CD.m' + 1),
      ψ (CD.faceLift L hS ((CD.K hMs hZ).gap j)).1 = κ + stripVal CD.Kk CD.e1 j.val := by
  have hK : 1 ≤ CD.Kk := by rw [CD.Kk_eq hS]; omega
  refine ⟨ψ (CD.faceLift L hS ((CD.K hMs hZ).gap (0 : Fin (CD.m' + 1)))).1 - 1, fun j => ?_⟩
  obtain ⟨t, ht⟩ := j
  induction t with
  | zero =>
    show _ = _ + stripVal CD.Kk CD.e1 0
    rw [show stripVal CD.Kk CD.e1 0 = 1 by unfold stripVal; rw [if_pos (by omega)]; rfl]
    have : (⟨0, ht⟩ : Fin (CD.m' + 1)) = 0 := rfl
    rw [this]; ring
  | succ t ih =>
    have ih' := ih (by omega)
    have hstep := CD.height_step hS hMs hZ hψ L ⟨t + 1, ht⟩
    have hprev : (⟨t + 1, ht⟩ : Fin (CD.m' + 1)) - 1 = ⟨t, by omega⟩ := by
      apply Fin.ext
      rw [Fin.coe_sub_one, if_neg (by intro h; simp [Fin.ext_iff] at h)]
      simp
    rw [hprev, ih', CD.copy_flow hτ hA hSN hpos] at hstep
    rw [hstep]
    show _ = _ + stripVal CD.Kk CD.e1 (t + 1)
    rw [stripVal_step CD.hn CD.he1 CD.he2 hK (by have := CD.hn; omega)]
    ring
theorem exists_align (hτ : τ.IsGood) (hZc : τ.ZeroClassBd) (hS : S.IsSimple) (hMs : M.IsSimple)
    (hZ : S.cut.IsSphere) {A B : Finset D} (hA : M.IsFamily A) (hB : M.IsFamily B)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hSB : det (τ.cls B) (τ.curveCls S) = det (τ.cls A) (τ.curveCls S))
    (hd : τ.cls A - τ.cls B = τ.curveCls S) {T : ℤ × ℤ} (hTΓ : det T (τ.curveCls S) = 1)
    (hpos : CA.APos A) :
    ∃ (L : CA.DPos τ) (c : ℤ),
      (∀ (i : ℕ) (hi : i - 1 < CD.m' + 1), CD.Kk < n + 1 + i → i ≤ n + 1 →
        CD.faceLift L hS ((CD.K hMs hZ).gap (⟨i - 1, hi⟩ : Fin (CD.m' + 1))) = τ.lGap S (c + i)) ∧
      (∀ (j : ℕ) (hj : 2 * CD.Kk + CD.e1 - 1 - j < CD.m' + 1),
        CD.Kk < n + 1 + (j + 1) → j + 1 ≤ n + 1 →
        CD.faceLift L hS ((CD.K hMs hZ).gap (⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩ : Fin (CD.m' + 1))) =
          τ.rGap S T (c + j - det (τ.cls A) T)) := by
  classical
  have hSNB : ((n + 1 : ℕ) : ℤ) = det (τ.cls B) (τ.curveCls S) := hSN.trans hSB.symm
  have hbL : CA.bL = S.hIn :=
    rbc_bL hZ hτ hS hA hB hSN hSB (d := 1) (by rw [one_smul]; exact hd) one_pos CA hpos
  obtain ⟨-, -, -, -, hE3'⟩ := CD.order hS
  obtain ⟨r₀, r₁, hE⟩ := hE3' hbL
  obtain ⟨L₀⟩ := CA.exists_dPos CD hZ τ
  set d₀ := S.outC (sIdx n 0) with hd₀
  set L := L₀.shift (τ.sPos S 0 - L₀.P (CA.disc.vert d₀)) with hL
  have hL0 : L.pt d₀ = (d₀, τ.sPos S 0) := by
    rw [hL, CylArc.DPos.shift_pt]
    congr 1; abel
  have hbase : τ.InStripD S (L.pt d₀) := by
    have h0 : τ.InStripD S (τ.sBase S) := Relation.ReflTransGen.refl
    have h := h0.α
    rw [TorusCoords.sBase, τ.cover.α_α] at h
    rw [hL0]; exact h
  have hall : ∀ d, τ.InStripD S (L.pt d) := L.inStripD_pt hZ hbase
  obtain ⟨ψA, hψA1, hψA2⟩ := TorusCoords.exists_height hτ A hA.balanced
  obtain ⟨ψB, hψB1, hψB2⟩ := TorusCoords.exists_height hτ B hB.balanced
  have hψA : τ.IsHeight A ψA := ⟨hψA1, hψA2⟩
  have hψB : τ.IsHeight B ψB := ⟨hψB1, hψB2⟩
  have hpA : TorusCoords.PosCross S A := fun i => hb_sum_sector hτ hA hSN i
  have hpB : TorusCoords.PosCross S B := fun i => hb_sum_sector hτ hB hSNB i
  obtain ⟨κ, hκ⟩ := CD.height_gap hτ hS hMs hZ hA hSN hpos hψA L
  obtain ⟨g, hg, hgd⟩ := rbc_cylPot hZ hτ hS hA hB hSN hSB (d := 1) (by rw [one_smul]; exact hd)
  have hconst : ∀ p, τ.InStripD S p →
      TorusCoords.rbcG (S := S) ψA ψB g p = TorusCoords.rbcG (S := S) ψA ψB g (τ.sBase S) :=
    fun p hp => TorusCoords.rbcG_cylReach hS hψA hψB hpA hpB hg hp
  have hdet : det (τ.cls A) (τ.cls B) ≠ 0 := by
    have hB' : τ.cls B = τ.cls A - τ.curveCls S := by rw [← hd]; abel
    rw [hB', GNW.det_sub_right, GNW.det_self, zero_sub, ← hSN]
    push_cast
    omega
  set c := κ - ψA (τ.lGap S 0).1 with hc
  have hKk := CD.Kk_eq hS
  refine ⟨L, c, ?_, ?_⟩
  ·
    intro i hi h1 h2
    have hi' : 2 * CD.Kk + CD.e1 - i < CD.m' + 1 := by have := CD.hn; omega
    have he := (hE i hi hi' h1 h2).1
    set q : Fin (n + 1) := ⟨(r₀ + i) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ with hq
    rw [CD.faceLift_gap' L hS hMs hZ, he]
    have hp : τ.InStripD S (S.outC (sIdx n (q.val : ℤ)), τ.sPos S (q.val : ℤ)) := by
      have h0 : τ.InStripD S (τ.cover.α (S.outC (sIdx n (q.val : ℤ)), τ.sPos S (q.val : ℤ))) :=
        TorusCoords.sr_cylReach_lgap (τ := τ) hS (τ.sPos_succ S) (q.val : ℤ)
      have h := h0.α
      rwa [τ.cover.α_α] at h
    obtain ⟨t, ht⟩ := TorusCoords.InStripD.eq_shift hτ hZc hS hA.balanced hB.balanced hdet hTΓ
      hp (hall (S.outC q)) (by rw [TorusCoords.rba_sIdx_fin]; rfl)
    have hpt : L.pt (S.outC q) =
        (S.outC (sIdx n (q.val : ℤ)), τ.sPos S (q.val : ℤ) + t • τ.curveCls S) := by
      rw [TorusCoords.rba_sIdx_fin]
      exact Prod.ext rfl ht
    rw [hpt, TorusCoords.rba_lGap_of_pos]
    congr 1
    have hh := hκ ⟨i - 1, hi⟩
    rw [CD.faceLift_gap' L hS hMs hZ, he, hpt, TorusCoords.rba_lGap_of_pos,
      TorusCoords.rba_height_lGap hψA hS hpA] at hh
    have hsv : stripVal CD.Kk CD.e1 (i - 1) = i := by
      unfold stripVal
      rw [if_pos (by omega)]
      omega
    rw [hsv] at hh
    linarith
  ·
    intro j hj h1 h2
    have hj1 : j + 1 - 1 < CD.m' + 1 := by have := CD.hn; omega
    have hj2 : 2 * CD.Kk + CD.e1 - (j + 1) < CD.m' + 1 := by have := CD.hn; omega
    have he := (hE (j + 1) hj1 hj2 h1 h2).2
    have hJ : (⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩ : Fin (CD.m' + 1)) =
        ⟨2 * CD.Kk + CD.e1 - (j + 1), hj2⟩ := Fin.ext (by simp only; omega)
    set q : Fin (n + 1) := ⟨(r₁ + (j + 1)) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ with hq
    set k : ℤ := (q.val : ℤ) with hk
    set T' : ℤ × ℤ := (L.pt (S.inC q)).2 - τ.sPos S k with hT'
    have hpt : L.pt (S.inC q) = (S.inC (sIdx n ((k - 1) + 1)), τ.sPos S ((k - 1) + 1) + T') := by
      rw [sub_add_cancel, hk, TorusCoords.rba_sIdx_fin]
      refine Prod.ext rfl ?_
      show (L.pt (S.inC q)).2 = τ.sPos S k + ((L.pt (S.inC q)).2 - τ.sPos S k)
      abel
    have hgapR : CD.faceLift L hS
        ((CD.K hMs hZ).gap (⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩ : Fin (CD.m' + 1))) =
        τ.rGap S T' (k - 1) := by
      rw [hJ, CD.faceLift_gap' L hS hMs hZ, he, hpt, TorusCoords.rba_rGap_inC hS]
    have hR0 : τ.InStripD S (τ.cover.α (L.pt (S.inC q))) := (hall _).α
    have hG := hconst _ hR0
    have hGsface : ∀ p : D × ℤ × ℤ, TorusCoords.rbcG (S := S) ψA ψB g p =
        ψA (τ.sface S p).1 - ψB (τ.sface S p).1 - g (τ.sface S p).2 := fun _ => rfl
    rw [hGsface, hGsface] at hG
    have hRface : τ.sface S (τ.cover.α (L.pt (S.inC q))) = τ.rGap S T' (k - 1) := by
      rw [hpt, TorusCoords.rba_rGap_inC hS]
    have hbaseface : τ.sface S (τ.sBase S) = τ.lGap S 0 := rfl
    rw [hRface, hbaseface, TorusCoords.rGap_snd hS, TorusCoords.lGap_snd hS] at hG
    rw [hψA.rGap, hψB.rGap, TorusCoords.rba_height_lGap hψA hS hpA,
      TorusCoords.rba_height_lGap hψB hS hpB] at hG
    have hgd' : g (S.cut.cornerFace (S.outC 0)) - g (S.cut.cornerFace (S.inC 0)) = 1 := hgd
    have hdetAB : det (τ.cls A) T' - det (τ.cls B) T' = det (τ.curveCls S) T' := by
      rw [← hd]; unfold det; simp only [Prod.fst_sub, Prod.snd_sub]; ring
    have hT'1 : det T' (τ.curveCls S) = 1 := by
      have : det (τ.curveCls S) T' = -det T' (τ.curveCls S) := by unfold det; ring
      linarith
    have hT'eq : T' = T + det T (T' - T) • τ.curveCls S := by
      have h0 : det (T' - T) (τ.curveCls S) = 0 := by
        have : det (T' - T) (τ.curveCls S) = det T' (τ.curveCls S) - det T (τ.curveCls S) := by
          unfold det; simp only [Prod.fst_sub, Prod.snd_sub]; ring
        rw [this, hT'1, hTΓ, sub_self]
      have := TorusCoords.rba_decomp hTΓ (T' - T)
      rw [h0, zero_smul, zero_add] at this
      rw [← this]; abel
    rw [hgapR, hT'eq, TorusCoords.rba_rGap_shift]
    congr 1
    have hh := hκ ⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩
    rw [hgapR, hT'eq, TorusCoords.rba_rGap_shift, hψA.rGap, TorusCoords.rba_height_lGap hψA hS hpA]
      at hh
    have hsv : stripVal CD.Kk CD.e1 (2 * CD.Kk + CD.e1 - 1 - j) = j := by
      unfold stripVal
      rw [if_neg (by omega), if_pos (by omega)]
      omega
    rw [hsv] at hh
    linarith
end CylDisc
end GNW.CMap
end

-- === MOD 204: GNW.TorusFiveRedBlue ===
section
namespace GNW.CMap.TorusCoords.FiveData
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ρ : G.RotationSystem} {τ : ρ.toCMap.TorusCoords} (F : FiveData ρ τ)
public def StripWalkLe {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0) (X Y : τ.SFace S0) (len : ℤ) : Prop :=
  ∃ p : (τ.stripGraph S0).Walk X Y, (p.length : ℤ) ≤ len
public noncomputable def RGap {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0) (j : ℤ) : τ.SFace S0 :=
  τ.rGap S0 F.T (j - det (τ.cls F.A) F.T)
public def IsRed {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0) (u v : ℤ) : Prop :=
  u ≤ v ∧ v - u + 1 < (n0 + 1 : ℤ) ∧ StripWalkLe S0 (τ.lGap S0 u) (F.RGap S0 v) (v - u + 1)
public def IsBlue {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0) (a b : ℤ) : Prop :=
  a ≤ b ∧ b - a + 1 < (n0 + 1 : ℤ) ∧ StripWalkLe S0 (τ.lGap S0 b) (F.RGap S0 (a - 1)) (b - a + 1)
section Shift
variable {F}
lemma stripWalkLe_sshift {n0 : ℕ} {S0 : ρ.toCMap.VFCurve n0} {X Y : τ.SFace S0} {len : ℤ}
    (w : ℤ × ℤ) (h : StripWalkLe S0 X Y len) :
    StripWalkLe S0 (τ.sshift S0 w X) (τ.sshift S0 w Y) len := by
  obtain ⟨p, hp⟩ := h
  let q : (τ.stripGraph S0).Walk (τ.sshift S0 w X) (τ.sshift S0 w Y) :=
    p.map (sshiftHom (τ := τ) (S := S0) w)
  have e : q.length = p.length := SimpleGraph.Walk.length_map _ _
  exact ⟨q, by rw [e]; exact hp⟩
lemma lGap_sub' {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0) (k : ℤ) :
    τ.lGap S0 (k - (n0 + 1)) = τ.sshift S0 (-τ.curveCls S0) (τ.lGap S0 k) := by
  have h := lGap_add (τ := τ) (S := S0) (k - (n0 + 1))
  rw [sub_add_cancel] at h
  rw [h, strip_sshift_neg]
lemma rGap_sub' {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0) (T : ℤ × ℤ) (k : ℤ) :
    τ.rGap S0 T (k - (n0 + 1)) = τ.sshift S0 (-τ.curveCls S0) (τ.rGap S0 T k) := by
  have h := rGap_add (τ := τ) (S := S0) T (k - (n0 + 1))
  rw [sub_add_cancel] at h
  rw [h, strip_sshift_neg]
lemma RGap_add {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0) (j : ℤ) :
    F.RGap S0 (j + (n0 + 1)) = τ.sshift S0 (τ.curveCls S0) (F.RGap S0 j) := by
  unfold RGap
  rw [show j + ((n0 : ℤ) + 1) - det (τ.cls F.A) F.T =
    (j - det (τ.cls F.A) F.T) + (n0 + 1) by ring, rGap_add]
lemma RGap_sub {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0) (j : ℤ) :
    F.RGap S0 (j - (n0 + 1)) = τ.sshift S0 (-τ.curveCls S0) (F.RGap S0 j) := by
  unfold RGap
  rw [show j - ((n0 : ℤ) + 1) - det (τ.cls F.A) F.T =
    (j - det (τ.cls F.A) F.T) - (n0 + 1) by ring, rGap_sub']
lemma isRed_add {n0 : ℕ} {S0 : ρ.toCMap.VFCurve n0} {u v : ℤ} (h : F.IsRed S0 u v) :
    F.IsRed S0 (u + (n0 + 1)) (v + (n0 + 1)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by linarith, by linarith, ?_⟩
  rw [lGap_add, RGap_add, show v + ((n0 : ℤ) + 1) - (u + (n0 + 1)) + 1 = v - u + 1 by ring]
  exact stripWalkLe_sshift _ h3
lemma isRed_sub {n0 : ℕ} {S0 : ρ.toCMap.VFCurve n0} {u v : ℤ} (h : F.IsRed S0 u v) :
    F.IsRed S0 (u - (n0 + 1)) (v - (n0 + 1)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by linarith, by linarith, ?_⟩
  rw [lGap_sub', RGap_sub, show v - ((n0 : ℤ) + 1) - (u - (n0 + 1)) + 1 = v - u + 1 by ring]
  exact stripWalkLe_sshift _ h3
lemma isBlue_add {n0 : ℕ} {S0 : ρ.toCMap.VFCurve n0} {a b : ℤ} (h : F.IsBlue S0 a b) :
    F.IsBlue S0 (a + (n0 + 1)) (b + (n0 + 1)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by linarith, by linarith, ?_⟩
  rw [lGap_add, show a + ((n0 : ℤ) + 1) - 1 = (a - 1) + (n0 + 1) by ring, RGap_add,
    show b + ((n0 : ℤ) + 1) - (a + (n0 + 1)) + 1 = b - a + 1 by ring]
  exact stripWalkLe_sshift _ h3
lemma isBlue_sub {n0 : ℕ} {S0 : ρ.toCMap.VFCurve n0} {a b : ℤ} (h : F.IsBlue S0 a b) :
    F.IsBlue S0 (a - (n0 + 1)) (b - (n0 + 1)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by linarith, by linarith, ?_⟩
  rw [lGap_sub', show a - ((n0 : ℤ) + 1) - 1 = (a - 1) - (n0 + 1) by ring, RGap_sub,
    show b - ((n0 : ℤ) + 1) - (a - (n0 + 1)) + 1 = b - a + 1 by ring]
  exact stripWalkLe_sshift _ h3
end Shift
lemma kℓ_le : (F.k : ℤ) * F.ℓ ≤ det (τ.cls F.A) (τ.curveCls F.S) := by
  have hN : 0 < det (τ.cls F.A) (τ.curveCls F.S) := by rw [← F.hSA]; positivity
  exact kℓ_le_N (XA := τ.cls F.A) (XB := τ.cls F.B) (a := F.a) (b := F.b)
    (by rw [cls_eq_card_smul F.hA F.hcA, F.hk]) (by rw [cls_eq_card_smul F.hB F.hcB, F.hℓ])
    F.hd F.hTΓ F.hSB hN
theorem redBlue_of_facts {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0)
    (hS0N : ((n0 + 1 : ℕ) : ℤ) = det (τ.cls F.A) (τ.curveCls F.S))
    (fact1 : ∀ x a b, F.IsBlue S0 a b → x + ((F.k : ℤ) - 1) < a → b < x + (n0 + 1) →
      ∃ u v, F.IsRed S0 u v ∧ TorusInterval.InMod (n0 + 1) u v x (x + ((F.k : ℤ) - 1) - 1))
    (fact2 : ∀ y u v, F.IsRed S0 u v → y + ((F.ℓ : ℤ) - 1) - 1 < u → v < y - 1 + (n0 + 1) →
      ∃ a b, F.IsBlue S0 a b ∧ TorusInterval.InMod (n0 + 1) a b y (y + ((F.ℓ : ℤ) - 1) - 1))
    (R₀ : ∃ u v, F.IsRed S0 u v ∧ v - u + 1 ≤ (F.k : ℤ) - 1) :
    (∀ x : ℤ, ∃ u v, F.IsRed S0 u v ∧ x ≤ u ∧ v ≤ x + ((F.k : ℤ) - 1) - 1) ∧
    (∀ y : ℤ, ∃ a b, F.IsBlue S0 a b ∧ y ≤ a ∧ b ≤ y + ((F.ℓ : ℤ) - 1) - 1) := by
  have hk : (2 : ℤ) ≤ F.k := by exact_mod_cast F.hk2
  have hl : (2 : ℤ) ≤ F.ℓ := by exact_mod_cast F.hℓ2
  have hkl := F.kℓ_le
  push_cast at hS0N
  rw [← hS0N] at hkl
  exact TorusInterval.red_blue_everywhere (n0 + 1) ((F.k : ℤ) - 1) ((F.ℓ : ℤ) - 1)
    (F.IsRed S0) (F.IsBlue S0) (by linarith) (by linarith)
    (by nlinarith [mul_nonneg (show (0 : ℤ) ≤ F.k - 2 by linarith) (show (0 : ℤ) ≤ F.ℓ - 2 by linarith)])
    (fun u v h => h.1) (fun u v h => isRed_add h) (fun u v h => isRed_sub h)
    (fun a b h => isBlue_add h) (fun a b h => isBlue_sub h) fact1 fact2 R₀
theorem red0 (hH : ¬ G.IsHamiltonian) {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0) (hS0 : S0.IsSimple)
    (hS0N : ((n0 + 1 : ℕ) : ℤ) = det (τ.cls F.A) (τ.curveCls F.S))
    (hS0Γ : τ.curveCls S0 = τ.curveCls F.S) :
    ∃ u v, F.IsRed S0 u v ∧ v - u + 1 ≤ (F.k : ℤ) - 1 := by
  classical
  have hMs := ρ.toCMap_isSimple
  have hSN : ((n0 + 1 : ℕ) : ℤ) = det (τ.cls F.A) (τ.curveCls S0) := by rw [hS0Γ]; exact hS0N
  have hZ : S0.cut.IsSphere := cut_isSphere_of_tight F.hT F.hτ F.hA hS0 hSN
  have hcross : det (τ.curveCls F.S') (τ.curveCls S0) ≠ 0 := by rw [hS0Γ]; exact F.hδ
  obtain ⟨CA, hpos, hCA⟩ :=
    exists_cylArc_short F.hT F.hτ F.hA S0 hS0 hSN F.S' F.hS' F.hS'A hcross
  have hn0 : (n0 : ℤ) = F.n := by
    have h1 := F.hSA
    rw [← hS0N] at h1
    have h2 : F.n + 1 = n0 + 1 := by exact_mod_cast h1
    omega
  have ha0 : (CA.a0 : ℤ) ≤ n0 + 1 - F.k := by
    have := F.hshort (CA.a0 : ℤ) (by positivity) (by rwa [hS0Γ] at hCA)
    rw [hn0]; exact this
  have hk2 : (2 : ℤ) ≤ F.k := by exact_mod_cast F.hk2
  obtain ⟨CD⟩ := CA.exists_cylDisc hS0
  have hKk := CD.Kk_eq hS0
  have hSB0 : det (τ.cls F.B) (τ.curveCls S0) = det (τ.cls F.A) (τ.curveCls S0) := by
    rw [hS0Γ]; exact F.hSB
  have hd0 : τ.cls F.A - τ.cls F.B = τ.curveCls S0 := by rw [hS0Γ]; exact F.hd
  have hT0 : det F.T (τ.curveCls S0) = 1 := by rw [hS0Γ]; exact F.hTΓ
  obtain ⟨L, c, hLs, hRs⟩ :=
    CD.exists_align F.hτ F.hZ hS0 hMs hZ F.hA F.hB hSN hSB0 hd0 hT0 hpos
  by_contra hno
  push_neg at hno
  apply hH
  refine fold_core F.h4 F.hnp ρ F.hT F.hτ F.hA F.hcA F.hk S0 hS0 hSN CA hpos CD hZ
    (s := CA.a0 + 1) (e := CA.a0 + F.k) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) ?_
  intro i j hi hj hsi hij hje
  have hi' : i - 1 < CD.m' + 1 := hi
  have hj' : 2 * CD.Kk + CD.e1 - 1 - j < CD.m' + 1 := hj
  show (j : ℤ) - i + 2 ≤ (CD.K hMs hZ).faceDist
    ((CD.K hMs hZ).gap (⟨i - 1, hi'⟩ : Fin (CD.m' + 1)))
    ((CD.K hMs hZ).gap (⟨2 * CD.Kk + CD.e1 - 1 - j, hj'⟩ : Fin (CD.m' + 1)))
  by_contra hlt
  push_neg at hlt
  obtain ⟨w, hw⟩ := CD.exists_strip_walk_faceDist L hS0 hMs hZ
    ((CD.K hMs hZ).gap (⟨i - 1, hi'⟩ : Fin (CD.m' + 1)))
    ((CD.K hMs hZ).gap (⟨2 * CD.Kk + CD.e1 - 1 - j, hj'⟩ : Fin (CD.m' + 1)))
  have eL := hLs i hi' (by omega) (by omega)
  have eR := hRs j hj' (by omega) (by omega)
  let w' : (τ.stripGraph S0).Walk (τ.lGap S0 (c + i)) (F.RGap S0 (c + j)) := w.copy eL eR
  have hlen : w'.length = w.length := SimpleGraph.Walk.length_copy _ _ _
  have hred : F.IsRed S0 (c + i) (c + j) := by
    refine ⟨by omega, by omega, w', ?_⟩
    rw [hlen]
    omega
  have := hno _ _ hred
  omega
end GNW.CMap.TorusCoords.FiveData
end

-- === MOD 205: GNW.TorusFiveRedBlueGen ===
section
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
public def IsRedG (τ : M.TorusCoords) (A : Finset D) (T : ℤ × ℤ) {n : ℕ} (S : M.VFCurve n) (u v : ℤ) :
    Prop :=
  u ≤ v ∧ v - u + 1 < (n + 1 : ℤ) ∧
    ∃ p : (τ.stripGraph S).Walk (τ.lGap S u) (τ.rGap S T (v - det (τ.cls A) T)),
      (p.length : ℤ) ≤ v - u + 1
public def IsBlueG (τ : M.TorusCoords) (A : Finset D) (T : ℤ × ℤ) {n : ℕ} (S : M.VFCurve n) (a b : ℤ) :
    Prop :=
  a ≤ b ∧ b - a + 1 < (n + 1 : ℤ) ∧
    ∃ p : (τ.stripGraph S).Walk (τ.lGap S b) (τ.rGap S T (a - 1 - det (τ.cls A) T)),
      (p.length : ℤ) ≤ b - a + 1
public def Fact1 (τ : M.TorusCoords) (A : Finset D) (T : ℤ × ℤ) {n : ℕ} (S : M.VFCurve n) (k : ℕ) :
    Prop :=
  ∀ x a b, τ.IsBlueG A T S a b → x + ((k : ℤ) - 1) < a → b < x + (n + 1) →
    ∃ u v, τ.IsRedG A T S u v ∧ TorusInterval.InMod (n + 1) u v x (x + ((k : ℤ) - 1) - 1)
namespace FiveData
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ρ : G.RotationSystem} {τ : ρ.toCMap.TorusCoords} (F : FiveData ρ τ)
lemma isRed_iff {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0) (u v : ℤ) :
    F.IsRed S0 u v ↔ τ.IsRedG F.A F.T S0 u v := Iff.rfl
lemma isBlue_iff {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0) (a b : ℤ) :
    F.IsBlue S0 a b ↔ τ.IsBlueG F.A F.T S0 a b := by
  unfold IsBlue IsBlueG StripWalkLe RGap
  rw [show a - 1 - det (τ.cls F.A) F.T = a - 1 - det (τ.cls F.A) F.T from rfl]
end FiveData
end GNW.CMap.TorusCoords
end

-- === MOD 206: GNW.TorusMirrorZero ===
section
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
namespace TorusCoords
private theorem mirror_zero_rev {τ : M.TorusCoords} (hZ : τ.ZeroClassBd) : τ.mirror.ZeroClassBd := by
  intro m hm hp
  have hm' : M.BalancedN m := by
    intro v
    have h := hm (M.vertEquiv v)
    have hfil : (Finset.univ.filter fun d => M.reverse.vert d = M.vertEquiv v) =
        Finset.univ.filter fun d => M.vert d = v := by
      apply Finset.filter_congr
      intro d _
      rw [CMap.reverse_vert]
      exact M.vertEquiv.injective.eq_iff
    rw [hfil] at h
    exact h
  have hp' : τ.pairN m = 0 := by
    have h1 := τ.mirror_pairN m
    exact Lattice.mirror.injective ((h1.symm.trans hp).trans (map_zero _).symm)
  obtain ⟨b, hb⟩ := hZ m hm' hp'
  refine ⟨fun f => -b (M.faceEquiv f), fun d => ?_⟩
  show M.flowN m d = -b (M.faceEquiv (M.reverse.face d)) - -b (M.faceEquiv (M.reverse.face (M.α d)))
  rw [CMap.faceEquiv_face, CMap.faceEquiv_face, M.α_α', hb d]
  ring
end TorusCoords
end GNW.CMap
end

-- === MOD 207: GNW.TorusFiveRedBlueFact2 ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
open GNW.TorusMirrorAux
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
public def rbmΨ : Perm (D × ℤ × ℤ) := Equiv.prodCongr (Equiv.refl D) Lattice.mirror.toEquiv
@[simp] lemma rbmΨ_apply (p : D × ℤ × ℤ) : (rbmΨ p : D × ℤ × ℤ) = (p.1, Lattice.mirror p.2) := rfl
lemma rbmΨ_rbmΨ (p : D × ℤ × ℤ) : rbmΨ (rbmΨ p) = p := by
  rcases p with ⟨d, z⟩
  simp
variable (τ : M.TorusCoords)
public def rbmE : Perm (D × ℤ × ℤ) := τ.cover.α * rbmΨ
lemma rbmE_apply (p : D × ℤ × ℤ) : τ.rbmE p = τ.cover.α (p.1, Lattice.mirror p.2) := rfl
lemma rbmΨ_α (p : D × ℤ × ℤ) : rbmΨ (τ.mirror.cover.α p) = τ.cover.α (rbmΨ p) := by
  rcases p with ⟨d, z⟩
  simp only [rbmΨ_apply, cover_α_apply, reverse_α, mirror_ω, map_add, lmirror_mirror]
lemma rbm_cover_φ_key (p : D × ℤ × ℤ) :
    τ.cover.φ (τ.rbmE (τ.mirror.cover.φ p)) = τ.rbmE p := by
  rcases p with ⟨d, z⟩
  simp only [rbmE_apply, cover_φ_apply, cover_α_apply, cover_σ_apply, φ_apply, reverse_σ,
    reverse_α, mirror_ω, map_add, lmirror_mirror, α_α', perm_apply_inv, τ.ω_α]
  refine Prod.ext rfl ?_
  simp only
  abel
lemma rbm_cover_φ : τ.mirror.cover.φ = τ.rbmE⁻¹ * τ.cover.φ⁻¹ * τ.rbmE⁻¹⁻¹ := by
  rw [inv_inv]
  refine Equiv.ext fun p => ?_
  apply τ.rbmE.injective
  rw [Perm.mul_apply, Perm.mul_apply, perm_apply_inv, Perm.eq_inv_iff_eq]
  exact τ.rbm_cover_φ_key p
public def rbmF₁ : τ.mirror.cover.Face ≃ τ.cover.Face :=
  Quotient.congr τ.rbmE fun a b => by
    show τ.mirror.cover.φ.SameCycle a b ↔ τ.cover.φ.SameCycle (τ.rbmE a) (τ.rbmE b)
    rw [τ.rbm_cover_φ, Perm.sameCycle_conj, inv_inv, Perm.sameCycle_inv]
lemma rbmF₁_face (p : D × ℤ × ℤ) :
    τ.rbmF₁ (τ.mirror.cover.face p) = τ.cover.face (τ.rbmE p) := rfl
variable {n : ℕ} (S : M.VFCurve n)
lemma rbm_cut_σ (hS : S.IsSimple) : S.reverse.cut.σ = S.cut.σ⁻¹ := by
  have hS' : S.reverse.IsSimple := (VFCurve.reverse_isSimple_iff S).2 hS
  refine Equiv.ext fun x => ?_
  rw [Perm.eq_inv_iff_eq]
  by_cases hx : ∃ i, x = M.σ (S.inC i) ∨ x = M.σ (S.outC i)
  · obtain ⟨i, hi | hi⟩ := hx
    · have h := VFCurve.cut_σ_inC hS' i
      simp only [VFCurve.reverse_inC, VFCurve.reverse_outC, reverse_σ, perm_inv_apply] at h
      rw [hi, h, VFCurve.cut_σ_outC hS i]
    · have h := VFCurve.cut_σ_outC hS' i
      simp only [VFCurve.reverse_inC, VFCurve.reverse_outC, reverse_σ, perm_inv_apply] at h
      rw [hi, h, VFCurve.cut_σ_inC hS i]
  · push_neg at hx
    have h1 : S.reverse.cut.σ x = M.σ⁻¹ x := by
      rw [VFCurve.cut_σ_of_ne (S := S.reverse) fun i => ⟨(hx i).1, (hx i).2⟩]
      rfl
    have h2 : S.cut.σ (M.σ⁻¹ x) = M.σ (M.σ⁻¹ x) := by
      refine VFCurve.cut_σ_of_ne fun i => ⟨fun h => (hx i).1 ?_, fun h => (hx i).2 ?_⟩
      · rw [← h, perm_apply_inv]
      · rw [← h, perm_apply_inv]
    rw [h1, h2, perm_apply_inv]
lemma rbm_cut_φ (hS : S.IsSimple) : S.reverse.cut.φ = M.α * S.cut.φ⁻¹ * M.α⁻¹ := by
  refine Equiv.ext fun x => ?_
  show S.reverse.cut.σ (M.α x) = M.α ((S.cut.σ * M.α)⁻¹ (M.α⁻¹ x))
  rw [rbm_cut_σ S hS, mul_inv_rev, Perm.mul_apply, α_inv_apply, α_inv_apply, α_α']
public def rbmF₂ (hS : S.IsSimple) : S.reverse.cut.Face ≃ S.cut.Face :=
  Quotient.congr M.α fun a b => by
    show S.reverse.cut.φ.SameCycle a b ↔ S.cut.φ.SameCycle (M.α a) (M.α b)
    rw [rbm_cut_φ S hS, Perm.sameCycle_conj, Perm.sameCycle_inv, α_inv_apply, α_inv_apply]
lemma rbmF₂_face (hS : S.IsSimple) (d : D) :
    rbmF₂ S hS (S.reverse.cut.face d) = S.cut.face (M.α d) := rfl
public def rbmΦ (hS : S.IsSimple) : τ.mirror.SFace S.reverse ≃ τ.SFace S :=
  Equiv.prodCongr τ.rbmF₁ (rbmF₂ S hS)
lemma rbmΦ_sface (hS : S.IsSimple) (p : D × ℤ × ℤ) :
    τ.rbmΦ S hS (τ.mirror.sface S.reverse p) = τ.sface S (τ.cover.α (rbmΨ p)) := rfl
lemma rbmΦ_sface_α (hS : S.IsSimple) (p : D × ℤ × ℤ) :
    τ.rbmΦ S hS (τ.mirror.sface S.reverse (τ.mirror.cover.α p)) = τ.sface S (rbmΨ p) := by
  rw [rbmΦ_sface, rbmΨ_α, τ.cover.α_α']
lemma rbm_sAt (hS : S.IsSimple) (X : τ.mirror.SFace S.reverse) (p : D × ℤ × ℤ) :
    τ.SAt S (τ.rbmΦ S hS X) (rbmΨ p) ↔ τ.mirror.SAt S.reverse X p := by
  unfold SAt
  rw [← rbmΦ_sface_α τ S hS, ← rbmΦ_sface τ S hS, (τ.rbmΦ S hS).injective.eq_iff,
    (τ.rbmΦ S hS).injective.eq_iff, or_comm]
lemma rbm_sameSV (hS : S.IsSimple) (p q : D × ℤ × ℤ) :
    SameSV S (rbmΨ p) (rbmΨ q) ↔ SameSV S.reverse p q := by
  unfold SameSV
  rw [rbm_cut_σ S hS, Perm.sameCycle_inv]
  simp only [rbmΨ_apply, Lattice.mirror.injective.eq_iff]
public def rbmIso (hS : S.IsSimple) : τ.mirror.stripGraph S.reverse ≃g τ.stripGraph S where
  toEquiv := τ.rbmΦ S hS
  map_rel_iff' := by
    intro X Y
    show τ.SAdj S (τ.rbmΦ S hS X) (τ.rbmΦ S hS Y) ↔ τ.mirror.SAdj S.reverse X Y
    constructor
    · rintro ⟨hne, p, q, hpq, hX, hY⟩
      refine ⟨fun h => hne (by rw [h]), rbmΨ p, rbmΨ q, ?_, ?_, ?_⟩
      · rw [← rbm_sameSV S hS, rbmΨ_rbmΨ, rbmΨ_rbmΨ]; exact hpq
      · rw [← rbm_sAt τ S hS, rbmΨ_rbmΨ]; exact hX
      · rw [← rbm_sAt τ S hS, rbmΨ_rbmΨ]; exact hY
    · rintro ⟨hne, p, q, hpq, hX, hY⟩
      exact ⟨fun h => hne ((τ.rbmΦ S hS).injective h), rbmΨ p, rbmΨ q,
        (rbm_sameSV S hS p q).2 hpq, (rbm_sAt τ S hS X p).2 hX, (rbm_sAt τ S hS Y q).2 hY⟩
lemma rbmIso_apply (hS : S.IsSimple) (X : τ.mirror.SFace S.reverse) :
    τ.rbmIso S hS X = τ.rbmΦ S hS X := rfl
lemma rbm_segDisp (i : Fin (n + 1)) :
    τ.mirror.segDisp S.reverse i = Lattice.mirror (τ.segDisp S i) := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  obtain ⟨G', hG'def⟩ : ∃ G' : D → ℤ × ℤ, ∀ e, G' e = Lattice.mirror (G (M.σ e)) :=
    ⟨_, fun _ => rfl⟩
  have hG' : ∀ d, G' (M.reverse.φ d) = G' d + τ.mirror.ω d := by
    intro d
    have h1 := hG (M.α d)
    rw [φ_apply, α_α', τ.ω_α] at h1
    rw [hG'def, hG'def, φ_apply, reverse_σ, reverse_α, perm_apply_inv, mirror_ω, ← map_add,
      h1]
    congr 1
    abel
  rw [sr_segDisp_eq (τ := τ.mirror) (S := S.reverse) hG' i, sr_segDisp_eq (τ := τ) (S := S) hG i,
    hG'def, hG'def]
  simp only [VFCurve.reverse_inC, VFCurve.reverse_outC, reverse_σ, perm_inv_apply, map_sub]
lemma rbm_sPos (k : ℤ) : τ.mirror.sPos S.reverse k = Lattice.mirror (τ.sPos S k) := by
  unfold sPos
  rw [τ.mirror_curveCls S, map_add, map_zsmul, map_sum]
  simp only [rbm_segDisp]
lemma rbm_sface_add (p : D × ℤ × ℤ) (w : ℤ × ℤ) :
    τ.sface S (p.1, p.2 + w) = τ.sshift S w (τ.sface S p) := rfl
lemma rbm_lGap (hS : S.IsSimple) (T : ℤ × ℤ) (k : ℤ) :
    τ.rbmΦ S hS (τ.mirror.lGap S.reverse k) = τ.sshift S (-T) (τ.rGap S T k) := by
  unfold lGap rGap
  rw [rbmΦ_sface_α, ← rbm_sface_add]
  simp only [rbmΨ_apply, VFCurve.reverse_outC, rbm_sPos, lmirror_mirror, add_neg_cancel_right]
lemma rbm_rGap (hS : S.IsSimple) (T : ℤ × ℤ) (k : ℤ) :
    τ.rbmΦ S hS (τ.mirror.rGap S.reverse (Lattice.mirror (-T)) k) =
      τ.sshift S (-T) (τ.lGap S k) := by
  unfold lGap rGap
  rw [rbmΦ_sface, ← rbm_sface_add]
  simp only [rbmΨ_apply, VFCurve.reverse_outC, reverse_σ, perm_inv_apply, rbm_sPos, map_add,
    lmirror_mirror, cover_α_apply]
  congr 2
  abel
variable {τ S}
lemma rbm_sshift_neg' (T : ℤ × ℤ) (X : τ.SFace S) : τ.sshift S T (τ.sshift S (-T) X) = X := by
  have h := strip_sshift_neg (τ := τ) (S := S) (-T) X
  rwa [neg_neg] at h
public def sshiftIso (w : ℤ × ℤ) : τ.stripGraph S ≃g τ.stripGraph S where
  toFun := τ.sshift S w
  invFun := τ.sshift S (-w)
  left_inv X := strip_sshift_neg w X
  right_inv X := rbm_sshift_neg' w X
  map_rel_iff' := stripGraph_adj_sshift w
lemma rbm_walk_len {G₁ : Type*} {G₂ : Type*} {H₁ : SimpleGraph G₁} {H₂ : SimpleGraph G₂}
    (e : H₁ ≃g H₂) {x y : G₁} {x' y' : G₂} (hx : e x = x') (hy : e y = y') (p : H₁.Walk x y) :
    ∃ q : H₂.Walk x' y', q.length = p.length :=
  ⟨(p.map e.toHom).copy hx hy, by rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map]⟩
lemma rbm_det_B {A B : Finset D} (hB : M.IsFamily B) (hd : τ.cls A - τ.cls B = τ.curveCls S)
    {T : ℤ × ℤ} (hTΓ : det T (τ.curveCls S) = 1) :
    det (τ.mirror.cls (B.image M.α)) (Lattice.mirror (-T)) = -det (τ.cls A) T - 1 := by
  rw [mirror_cls, cls_reverse hB]
  have hB' : τ.cls B = τ.cls A - τ.curveCls S := by rw [← hd]; abel
  rw [hB']
  unfold det at hTΓ ⊢
  simp only [Lattice.mirror_apply, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub]
  linear_combination -hTΓ
theorem rbm_red_blue (hS : S.IsSimple) {A B : Finset D} (hB : M.IsFamily B)
    (hd : τ.cls A - τ.cls B = τ.curveCls S) {T : ℤ × ℤ} (hTΓ : det T (τ.curveCls S) = 1)
    {u v : ℤ} (h : τ.IsRedG A T S u v) :
    τ.mirror.IsBlueG (B.image M.α) (Lattice.mirror (-T)) S.reverse
      (u - det (τ.cls A) T) (v - det (τ.cls A) T) := by
  obtain ⟨h1, h2, p, hp⟩ := h
  refine ⟨by linarith, by linarith, ?_⟩
  rw [rbm_det_B hB hd hTΓ,
    show u - det (τ.cls A) T - 1 - (-det (τ.cls A) T - 1) = u by ring]
  obtain ⟨p₀, hp₀⟩ := rbm_walk_len (sshiftIso (τ := τ) (S := S) (-T)) rfl rfl p
  obtain ⟨q, hq⟩ := rbm_walk_len (τ.rbmIso S hS).symm
    ((Equiv.symm_apply_eq _).2 (rbm_rGap τ S hS T u).symm)
    ((Equiv.symm_apply_eq _).2 (rbm_lGap τ S hS T (v - det (τ.cls A) T)).symm) p₀
  refine ⟨q.reverse, ?_⟩
  rw [SimpleGraph.Walk.length_reverse, hq, hp₀]
  linarith
theorem rbm_red_blue' (hS : S.IsSimple) {A B : Finset D} (hB : M.IsFamily B)
    (hd : τ.cls A - τ.cls B = τ.curveCls S) {T : ℤ × ℤ} (hTΓ : det T (τ.curveCls S) = 1)
    {u v : ℤ} (h : τ.mirror.IsRedG (B.image M.α) (Lattice.mirror (-T)) S.reverse u v) :
    τ.IsBlueG A T S (u + det (τ.cls A) T + 1) (v + det (τ.cls A) T + 1) := by
  obtain ⟨h1, h2, p, hp⟩ := h
  refine ⟨by linarith, by linarith, ?_⟩
  have e1 : v - det (τ.mirror.cls (B.image M.α)) (Lattice.mirror (-T)) =
      v + det (τ.cls A) T + 1 := by rw [rbm_det_B hB hd hTΓ]; ring
  rw [show u + det (τ.cls A) T + 1 - 1 - det (τ.cls A) T = u by ring]
  obtain ⟨q, hq⟩ := rbm_walk_len (τ.rbmIso S hS) (rbm_lGap τ S hS T u)
    (y' := τ.sshift S (-T) (τ.lGap S (v + det (τ.cls A) T + 1)))
    (by rw [rbmIso_apply, e1]; exact rbm_rGap τ S hS T (v + det (τ.cls A) T + 1)) p
  obtain ⟨q₁, hq₁⟩ := rbm_walk_len (sshiftIso (τ := τ) (S := S) T) (rbm_sshift_neg' T _)
    (rbm_sshift_neg' T _) q
  refine ⟨q₁.reverse, ?_⟩
  rw [SimpleGraph.Walk.length_reverse, hq₁, hq]
  linarith
namespace FiveData
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ρ : G.RotationSystem} {τ : ρ.toCMap.TorusCoords} (F : FiveData ρ τ)
theorem fact2_of_mirror {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0) (hS0 : S0.IsSimple)
    (hS0Γ : τ.curveCls S0 = τ.curveCls F.S)
    (h1 : τ.mirror.Fact1 (F.B.image ρ.toCMap.α) (Lattice.mirror (-F.T)) S0.reverse F.ℓ) :
    ∀ y u v, F.IsRed S0 u v → y + ((F.ℓ : ℤ) - 1) - 1 < u → v < y - 1 + (n0 + 1) →
      ∃ a b, F.IsBlue S0 a b ∧
        TorusInterval.InMod (n0 + 1) a b y (y + ((F.ℓ : ℤ) - 1) - 1) := by
  have hd : τ.cls F.A - τ.cls F.B = τ.curveCls S0 := by rw [hS0Γ]; exact F.hd
  have hT : det F.T (τ.curveCls S0) = 1 := by rw [hS0Γ]; exact F.hTΓ
  intro y u v hr hy hv
  have hb := rbm_red_blue hS0 F.hB hd hT ((F.isRed_iff S0 u v).1 hr)
  obtain ⟨u', v', hr', j, hj1, hj2⟩ :=
    h1 (y - det (τ.cls F.A) F.T - 1) _ _ hb (by linarith) (by linarith)
  refine ⟨u' + det (τ.cls F.A) F.T + 1, v' + det (τ.cls F.A) F.T + 1,
    (F.isBlue_iff S0 _ _).2 (rbm_red_blue' hS0 F.hB hd hT hr'), j, ?_, ?_⟩
  · linarith
  · linarith
theorem mirror_hyps {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0) (hS0 : S0.IsSimple)
    (hS0N : ((n0 + 1 : ℕ) : ℤ) = det (τ.cls F.A) (τ.curveCls F.S))
    (hS0Γ : τ.curveCls S0 = τ.curveCls F.S) :
    ρ.reverse.toCMap.IsTorus ∧ τ.mirror.IsGood ∧ τ.mirror.ZeroClassBd ∧
    ρ.reverse.toCMap.IsFamily (F.B.image ρ.toCMap.α) ∧
    ρ.reverse.toCMap.IsFamily (F.A.image ρ.toCMap.α) ∧
    (∀ C ∈ ρ.reverse.toCMap.famCycles (F.B.image ρ.toCMap.α),
      τ.mirror.cls C = Lattice.mirror (-F.b)) ∧
    (ρ.reverse.toCMap.famCycles (F.B.image ρ.toCMap.α)).card = F.ℓ ∧
    S0.reverse.IsSimple ∧
    ((n0 + 1 : ℕ) : ℤ) = det (τ.mirror.cls (F.B.image ρ.toCMap.α)) (τ.mirror.curveCls S0.reverse) ∧
    det (τ.mirror.cls (F.A.image ρ.toCMap.α)) (τ.mirror.curveCls S0.reverse) =
      det (τ.mirror.cls (F.B.image ρ.toCMap.α)) (τ.mirror.curveCls S0.reverse) ∧
    τ.mirror.cls (F.B.image ρ.toCMap.α) - τ.mirror.cls (F.A.image ρ.toCMap.α) =
      τ.mirror.curveCls S0.reverse ∧
    det (Lattice.mirror (-F.T)) (τ.mirror.curveCls S0.reverse) = 1 := by
  have hdm : ∀ x y : ℤ × ℤ, det (Lattice.mirror (-x)) (Lattice.mirror y) = det x y := by
    rintro ⟨x1, x2⟩ ⟨y1, y2⟩
    show (-x1) * (-y2) - (-(-x2)) * y1 = x1 * y2 - x2 * y1
    ring
  have hclsA : τ.mirror.cls (F.A.image ρ.toCMap.α) = Lattice.mirror (-τ.cls F.A) := by
    rw [τ.mirror_cls, cls_reverse F.hA]
  have hclsB : τ.mirror.cls (F.B.image ρ.toCMap.α) = Lattice.mirror (-τ.cls F.B) := by
    rw [τ.mirror_cls, cls_reverse F.hB]
  have hcS := τ.mirror_curveCls S0
  refine ⟨?_, F.hτ.mirror, mirror_zero_rev F.hZ, ?_, ?_, ?_, ?_, (VFCurve.reverse_isSimple_iff S0).2 hS0,
    ?_, ?_, ?_, ?_⟩
  · rw [SimpleGraph.RotationSystem.reverse_toCMap]
    exact (CMap.reverse_isTorus_iff ρ.toCMap).2 F.hT
  · exact (CMap.reverse_isFamily_iff (M := ρ.toCMap) _).2 F.hB.reverse
  · exact (CMap.reverse_isFamily_iff (M := ρ.toCMap) _).2 F.hA.reverse
  · intro C hC
    rw [SimpleGraph.RotationSystem.reverse_toCMap, CMap.reverse_famCycles, F.hB.famCycles_reverse,
      Finset.mem_image] at hC
    obtain ⟨C0, hC0, rfl⟩ := hC
    rw [τ.mirror_cls, cls_reverse (F.hB.mem_famCycles hC0).1.isFamily, F.hcB C0 hC0]
  · rw [SimpleGraph.RotationSystem.reverse_toCMap, CMap.reverse_famCycles, F.hB.famCycles_reverse,
      Finset.card_image_of_injective _ (Finset.image_injective ρ.toCMap.α.injective), F.hℓ]
  · rw [hclsB, hcS, hdm, hS0Γ, F.hSB]; exact hS0N
  · rw [hclsA, hclsB, hcS, hdm, hdm, hS0Γ, F.hSB]
  · rw [hclsA, hclsB, hcS, ← map_sub, hS0Γ, ← F.hd]
    congr 1
    abel
  · rw [hcS, hdm, hS0Γ]; exact F.hTΓ
end FiveData
end GNW.CMap.TorusCoords
end

-- === MOD 219: GNW.TorusFiveBlueArcBase ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
public structure BlueCtx (τ : M.TorusCoords) where
  hτ : τ.IsGood
  hZ : τ.ZeroClassBd
  n : ℕ
  S : M.VFCurve n
  hS : S.IsSimple
  A : Finset D
  hA : M.IsFamily A
  hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)
  B : Finset D
  hB : M.Balanced B
  hAB : det (τ.cls A) (τ.cls B) ≠ 0
  T : ℤ × ℤ
  hT : det T (τ.curveCls S) = 1
  hR : ∀ k, τ.InStrip S (τ.rGap S T k)
  ψ : τ.cover.Face → ℤ
  hψ : τ.IsHeight A ψ
  hψL : ∀ k, ψ (τ.lGap S k).1 = k
namespace BlueCtx
variable {τ : M.TorusCoords} (C : BlueCtx τ)
lemma ψ_adj {X Y : τ.SFace C.S} (h : (τ.stripGraph C.S).Adj X Y) : |C.ψ X.1 - C.ψ Y.1| ≤ 1 :=
  C.hψ.sLip C.hA X Y h
lemma ψ_atV {X Y : τ.SFace C.S} {u : D × ℤ × ℤ} (hX : τ.AtV C.S X u) (hY : τ.AtV C.S Y u) :
    |C.ψ X.1 - C.ψ Y.1| ≤ 1 := by
  by_cases h : X = Y
  · rw [h, sub_self, abs_zero]; exact zero_le_one
  · exact C.ψ_adj (hX.adj hY h)
lemma ψ_rGap (k : ℤ) : C.ψ (τ.rGap C.S C.T k).1 = k + det (τ.cls C.A) C.T := by
  rw [C.hψ.rGap (S := C.S) C.T k, C.hψL]
lemma ψ_sshift (X : τ.SFace C.S) (t : ℤ) :
    C.ψ (τ.sshift C.S (t • τ.curveCls C.S) X).1 = C.ψ X.1 + t * (C.n + 1) := by
  show C.ψ (τ.shiftFace (t • τ.curveCls C.S) X.1) = _
  rw [C.hψ.shift]
  have h := C.hSA
  push_cast at h
  rw [h]
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring
lemma lGap_inj {k k' : ℤ} (h : τ.lGap C.S k = τ.lGap C.S k') : k = k' := by
  have := congrArg (fun X : τ.SFace C.S => C.ψ X.1) h
  simpa only [C.hψL] using this
lemma rGap_inj {k k' : ℤ} (h : τ.rGap C.S C.T k = τ.rGap C.S C.T k') : k = k' := by
  have := congrArg (fun X : τ.SFace C.S => C.ψ X.1) h
  simp only [C.ψ_rGap] at this
  linarith
lemma corner (i : Fin (C.n + 1)) (z : ℤ × ℤ) :
    C.ψ (τ.cover.cornerFace (C.S.outC i, z)) = C.ψ (τ.cover.cornerFace (C.S.inC i, z)) + 1 := by
  have h : C.ψ (τ.cover.cornerFace (C.S.outC i, z)) - C.ψ (τ.cover.cornerFace (C.S.inC i, z)) = 1 :=
    potential_tight C.hτ C.hA (Q := fun c => C.ψ (τ.cover.cornerFace (c, z)))
      (fun c => C.hψ.rot (c, z)) C.S C.hSA i
  linarith
lemma sameSV_outC {u : D × ℤ × ℤ} {i : Fin (C.n + 1)} (hu : u.1 ∈ C.S.sector i) :
    SameSV C.S u (C.S.outC i, u.2) :=
  sameSV_of_cut_vert rfl ((VFCurve.cut_vert_eq_outC_iff C.hS i u.1).2 hu)
lemma sameSV_inC {u : D × ℤ × ℤ} {i : Fin (C.n + 1)} (hv : M.vert u.1 = C.S.vertex i)
    (hu : u.1 ∉ C.S.sector i) : SameSV C.S u (C.S.inC i, u.2) :=
  sameSV_of_cut_vert rfl ((VFCurve.cut_vert_eq_inC_iff C.hS i u.1).2 ⟨hv, hu⟩)
lemma inC_corner {u q : D × ℤ × ℤ} (hq : SameSV C.S u q) {j : Fin (C.n + 1)}
    (h : q.1 = C.S.inC j) : M.vert u.1 = C.S.vertex j ∧ u.1 ∉ C.S.sector j :=
  (VFCurve.cut_vert_eq_inC_iff C.hS j u.1).1 (by rw [← h]; exact hq.cut_vert)
lemma outC_corner {u q : D × ℤ × ℤ} (hq : SameSV C.S u q) {j : Fin (C.n + 1)}
    (h : q.1 = C.S.outC j) : u.1 ∈ C.S.sector j :=
  (VFCurve.cut_vert_eq_outC_iff C.hS j u.1).1 (by rw [← h]; exact hq.cut_vert)
lemma scf_outC_fst (z : ℤ × ℤ) (i : Fin (C.n + 1)) :
    (τ.scf C.S (C.S.outC i, z)).1 = τ.cover.cornerFace (C.S.inC i, z) := by
  rw [scf_fst]
  show τ.cover.face (C.S.cut.σ (C.S.outC i), z) = τ.cover.face (M.σ (C.S.inC i), z)
  rw [VFCurve.cut_σ_outC C.hS]
lemma scf_inC_fst (z : ℤ × ℤ) (i : Fin (C.n + 1)) :
    (τ.scf C.S (C.S.inC i, z)).1 = τ.cover.cornerFace (C.S.outC i, z) := by
  rw [scf_fst]
  show τ.cover.face (C.S.cut.σ (C.S.inC i), z) = τ.cover.face (M.σ (C.S.outC i), z)
  rw [VFCurve.cut_σ_inC C.hS]
lemma ccf_outC_snd (z : ℤ × ℤ) (i : Fin (C.n + 1)) :
    (τ.ccf C.S (C.S.outC i, z)).2 = C.S.hOut :=
  (ccf_snd _).trans (VFCurve.cut_cornerFace_outC C.hS i 0)
lemma ccf_inC_snd (z : ℤ × ℤ) (i : Fin (C.n + 1)) :
    (τ.ccf C.S (C.S.inC i, z)).2 = C.S.hIn :=
  (ccf_snd _).trans (VFCurve.cut_cornerFace_inC C.hS i 0)
lemma lcopy_vals {u : D × ℤ × ℤ} {i : Fin (C.n + 1)} (hu : u.1 ∈ C.S.sector i)
    {X Y : τ.SFace C.S} (hX : τ.AtV C.S X u) (hY : τ.AtV C.S Y u) (hXY : C.ψ Y.1 = C.ψ X.1 + 1) :
    C.ψ (τ.scf C.S (C.S.outC i, u.2)).1 = C.ψ X.1 ∧
      C.ψ (τ.ccf C.S (C.S.outC i, u.2)).1 = C.ψ Y.1 := by
  have hsv := C.sameSV_outC hu
  have hA : τ.AtV C.S (τ.scf C.S (C.S.outC i, u.2)) u := (atV_scf _).congr hsv.symm
  have hB : τ.AtV C.S (τ.ccf C.S (C.S.outC i, u.2)) u := (atV_ccf _).congr hsv.symm
  have hc := C.corner i u.2
  rw [← C.scf_outC_fst, ← ccf_fst (τ := τ) (S := C.S)] at hc
  have h1 := C.ψ_atV hA hX
  have h2 := C.ψ_atV hA hY
  have h3 := C.ψ_atV hB hX
  have h4 := C.ψ_atV hB hY
  rw [abs_le] at h1 h2 h3 h4
  constructor <;> omega
lemma rcopy_vals {u : D × ℤ × ℤ} {i : Fin (C.n + 1)} (hv : M.vert u.1 = C.S.vertex i)
    (hu : u.1 ∉ C.S.sector i) {X Y : τ.SFace C.S} (hX : τ.AtV C.S X u) (hY : τ.AtV C.S Y u)
    (hXY : C.ψ Y.1 = C.ψ X.1 + 1) :
    C.ψ (τ.scf C.S (C.S.inC i, u.2)).1 = C.ψ Y.1 ∧
      C.ψ (τ.ccf C.S (C.S.inC i, u.2)).1 = C.ψ X.1 := by
  have hsv := C.sameSV_inC hv hu
  have hA : τ.AtV C.S (τ.scf C.S (C.S.inC i, u.2)) u := (atV_scf _).congr hsv.symm
  have hB : τ.AtV C.S (τ.ccf C.S (C.S.inC i, u.2)) u := (atV_ccf _).congr hsv.symm
  have hc := C.corner i u.2
  rw [← C.scf_inC_fst, ← ccf_fst (τ := τ) (S := C.S)] at hc
  have h1 := C.ψ_atV hA hX
  have h2 := C.ψ_atV hA hY
  have h3 := C.ψ_atV hB hX
  have h4 := C.ψ_atV hB hY
  rw [abs_le] at h1 h2 h3 h4
  constructor <;> omega
lemma exists_noncut {X : τ.SFace C.S} {u : D × ℤ × ℤ} (hX : τ.AtV C.S X u)
    (hnc : ∀ q : D × ℤ × ℤ, SameSV C.S u q → C.S.cut.cornerFace q.1 = X.2 →
      ∀ j, q.1 ≠ C.S.inC j ∧ q.1 ≠ C.S.outC j) :
    ∃ q, SameSV C.S u q ∧ (∀ j, q.1 ≠ C.S.inC j ∧ q.1 ≠ C.S.outC j) ∧
      τ.scf C.S q = X ∧ τ.ccf C.S q = X := by
  obtain ⟨q, hq, hXq⟩ := hX.cases
  have hc : C.S.cut.cornerFace q.1 = X.2 := by
    rcases hXq with h | h
    · rw [h]; exact (scf_snd q).symm
    · rw [h]; exact (ccf_snd q).symm
  have hn := hnc q hq hc
  have he : τ.scf C.S q = τ.ccf C.S q := scf_eq_ccf hn
  rcases hXq with h | h
  · exact ⟨q, hq, hn, h.symm, he.symm.trans h.symm⟩
  · exact ⟨q, hq, hn, he.trans h.symm, h.symm⟩
lemma sah_shift {p q : D × ℤ × ℤ} (hp : τ.InStripD C.S p) (hq : τ.InStripD C.S q)
    (h : p.1 = q.1) :
    ∃ t : ℤ, τ.sface C.S q = τ.sshift C.S (t • τ.curveCls C.S) (τ.sface C.S p) := by
  obtain ⟨t, ht⟩ := InStripD.eq_shift C.hτ C.hZ C.hS C.hA.balanced C.hB C.hAB C.hT hp hq h
  refine ⟨t, ?_⟩
  have e : q = shift (t • τ.curveCls C.S) p := Prod.ext h.symm ht
  rw [e]
  rfl
theorem lGap_of_hOut {X : τ.SFace C.S} (hX : τ.InStrip C.S X) (h : X.2 = C.S.hOut) :
    ∃ k, X = τ.lGap C.S k := by
  obtain ⟨p, hp, rfl⟩ := (inStrip_iff C.hS X).1 hX
  have hc : C.S.cut.face p.1 = C.S.cut.cornerFace (C.S.outC 0) := h
  obtain ⟨i, hi⟩ : ∃ i, M.face p.1 = C.S.face i := by
    by_contra hno
    push_neg at hno
    exact (VFCurve.cut_face_ne_new_of_not_mem hno).2 hc
  obtain ⟨p', hp', hp'1, hp'f⟩ := SixData.sah_anchor C.hS hp (Or.inl ⟨rfl, rfl⟩) hi
    ((VFCurve.cut_face_eq_outC_iff C.hS hi).1 hc)
  have hsf : τ.sface C.S p' = τ.sface C.S p := by
    refine Prod.ext hp'f ?_
    show C.S.cut.face p'.1 = C.S.cut.face p.1
    rw [hc, hp'1, ← VFCurve.cut_cornerFace_outC C.hS i 0, C.S.cut.cornerFace_eq]
    rfl
  have hq : τ.InStripD C.S
      (τ.cover.α (C.S.outC (sIdx C.n ((i : ℕ) : ℤ)), τ.sPos C.S ((i : ℕ) : ℤ))) :=
    sr_cylReach_lgap C.hS (τ.sPos_succ C.S) _
  rw [sIdx_fin] at hq
  obtain ⟨t, ht⟩ := C.sah_shift hq hp' hp'1.symm
  refine ⟨((i : ℕ) : ℤ) + t * (C.n + 1), ?_⟩
  rw [lGap_add_zsmul, ← hsf, ht]
  unfold lGap
  rw [sIdx_fin]
theorem rGap_of_hIn {X : τ.SFace C.S} (hX : τ.InStrip C.S X) (h : X.2 = C.S.hIn) :
    ∃ k, X = τ.rGap C.S C.T k := by
  obtain ⟨p, hp, rfl⟩ := (inStrip_iff C.hS X).1 hX
  have hc : C.S.cut.face p.1 = C.S.cut.cornerFace (C.S.inC 0) := h
  obtain ⟨i, hi⟩ : ∃ i, M.face p.1 = C.S.face i := by
    by_contra hno
    push_neg at hno
    exact (VFCurve.cut_face_ne_new_of_not_mem hno).1 hc
  obtain ⟨p', hp', hp'1, hp'f⟩ := SixData.sah_anchor C.hS hp (Or.inr ⟨rfl, rfl⟩) hi
    ((VFCurve.cut_face_eq_inC_iff C.hS hi).1 hc)
  have hcx : C.S.cut.face (M.α (C.S.inC (i + 1))) = C.S.cut.cornerFace (C.S.inC 0) := by
    rw [← VFCurve.cut_cornerFace_inC C.hS (i + 1) 0, C.S.cut.cornerFace_eq]
    rfl
  have hsf : τ.sface C.S p' = τ.sface C.S p := by
    refine Prod.ext hp'f ?_
    show C.S.cut.face p'.1 = C.S.cut.face p.1
    rw [hc, hp'1, hcx]
  have hqR : τ.sface C.S (M.σ (C.S.outC i), τ.sPos C.S ((i : ℕ) : ℤ) + C.T) =
      τ.rGap C.S C.T ((i : ℕ) : ℤ) := by
    unfold rGap
    rw [sIdx_fin]
  have hq : τ.InStripD C.S (M.σ (C.S.outC i), τ.sPos C.S ((i : ℕ) : ℤ) + C.T) := by
    obtain ⟨r, hr, hr'⟩ := (inStrip_iff C.hS _).1 (C.hR ((i : ℕ) : ℤ))
    rw [← hqR] at hr'
    exact hr.cylReach (sr_cylReach_of_sface_eq C.hS hr')
  have hqi : M.face (M.σ (C.S.outC i)) = C.S.face i := rfl
  have hqc : C.S.cut.face (M.σ (C.S.outC i)) = C.S.cut.cornerFace (C.S.inC 0) := by
    rw [← VFCurve.cut_cornerFace_inC_eq_face C.hS i, VFCurve.cut_cornerFace_inC C.hS i 0]
  obtain ⟨q', hq', hq'1, hq'f⟩ := SixData.sah_anchor C.hS hq (Or.inr ⟨rfl, rfl⟩) hqi
    ((VFCurve.cut_face_eq_inC_iff C.hS hqi).1 hqc)
  have hqsf : τ.sface C.S q' =
      τ.sface C.S (M.σ (C.S.outC i), τ.sPos C.S ((i : ℕ) : ℤ) + C.T) := by
    refine Prod.ext hq'f ?_
    show C.S.cut.face q'.1 = C.S.cut.face (M.σ (C.S.outC i))
    rw [hqc, hq'1, hcx]
  obtain ⟨t, ht⟩ := C.sah_shift hq' hp' (hq'1.trans hp'1.symm)
  refine ⟨((i : ℕ) : ℤ) + t * (C.n + 1), ?_⟩
  rw [rGap_add_zsmul, ← hsf, ht, hqsf, hqR]
lemma face_shift {X Y : τ.SFace C.S} (hX : τ.InStrip C.S X) (hY : τ.InStrip C.S Y)
    (h : X.2 = Y.2) (hin : X.2 ≠ C.S.hIn) (hout : X.2 ≠ C.S.hOut) :
    ∃ t : ℤ, Y = τ.sshift C.S (t • τ.curveCls C.S) X :=
  inStrip_sface_eq_shift C.hτ C.hZ C.hS C.hA.balanced C.hB C.hAB C.hT hX hY h hin hout
lemma vert_shift {u v : D × ℤ × ℤ} (hu : τ.InStripD C.S u) (hv : τ.InStripD C.S v)
    (h : C.S.cut.vert u.1 = C.S.cut.vert v.1) :
    ∃ t : ℤ, SameSV C.S (u.1, u.2 + t • τ.curveCls C.S) v := by
  have hw : SameSV C.S v (u.1, v.2) := sameSV_of_cut_vert rfl h.symm
  have hw' : τ.InStripD C.S (u.1, v.2) := hv.cylReach (cylReach_of_sameSV hw)
  obtain ⟨t, ht⟩ := InStripD.eq_shift C.hτ C.hZ C.hS C.hA.balanced C.hB C.hAB C.hT hu hw' rfl
  refine ⟨t, ?_⟩
  have e : (u.1, u.2 + t • τ.curveCls C.S) = (u.1, v.2) := Prod.ext rfl ht.symm
  rw [e]
  exact hw.symm
end BlueCtx
end GNW.CMap.TorusCoords
end

-- === MOD 220: GNW.TorusFiveBlueArcStrip ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
namespace BlueCtx
variable {τ : M.TorusCoords} (C : BlueCtx τ)
public def Cand (lo hi : ℤ) (m : ℕ) : Prop :=
  ∃ (Z : ℕ → τ.SFace C.S) (V : ℕ → D × ℤ × ℤ) (c : ℤ), τ.InStrip C.S (Z 0) ∧
    (∀ k ≤ m, τ.AtV C.S (Z k) (V k) ∧ τ.AtV C.S (Z (k + 1)) (V k)) ∧
    (∀ k ≤ m + 1, C.ψ (Z k).1 = c + k) ∧ (Z 0).2 = C.S.hIn ∧ (Z (m + 1)).2 = C.S.hOut ∧
    lo ≤ c ∧ c + m + 1 ≤ hi
public structure BStrip where
  m : ℕ
  Z : ℕ → τ.SFace C.S
  V : ℕ → D × ℤ × ℤ
  c : ℤ
  inStrip0 : τ.InStrip C.S (Z 0)
  atL : ∀ k ≤ m, τ.AtV C.S (Z k) (V k)
  atR : ∀ k ≤ m, τ.AtV C.S (Z (k + 1)) (V k)
  up : ∀ k ≤ m + 1, C.ψ (Z k).1 = c + k
  hm : m + 1 ≤ C.n
  start : (Z 0).2 = C.S.hIn
  stop : (Z (m + 1)).2 = C.S.hOut
  hole : ∀ k, 1 ≤ k → k ≤ m → (Z k).2 ≠ C.S.hIn ∧ (Z k).2 ≠ C.S.hOut
  rcopy0 : ∀ k ≤ m, ∀ i, M.vert (V k).1 = C.S.vertex i → (V k).1 ∉ C.S.sector i → k = 0
  lcopym : ∀ k ≤ m, ∀ i, (V k).1 ∈ C.S.sector i → k = m
lemma inStrip_chain {m : ℕ} {Z : ℕ → τ.SFace C.S} {V : ℕ → D × ℤ × ℤ}
    (h0 : τ.InStrip C.S (Z 0))
    (hat : ∀ k ≤ m, τ.AtV C.S (Z k) (V k) ∧ τ.AtV C.S (Z (k + 1)) (V k)) :
    ∀ k ≤ m + 1, τ.InStrip C.S (Z k) := by
  intro k hk
  induction k with
  | zero => exact h0
  | succ k ih =>
    obtain ⟨h1, h2⟩ := hat k (by omega)
    exact AtV.inStrip C.hS (AtV.inStripD C.hS (ih (by omega)) h1) h2
theorem exists_bStrip {lo hi : ℤ} (hlh : hi - lo ≤ C.n) {m0 : ℕ} (h0 : C.Cand lo hi m0) :
    ∃ B : C.BStrip, lo ≤ B.c ∧ B.c + B.m + 1 ≤ hi := by
  classical
  have hex : ∃ m, C.Cand lo hi m := ⟨m0, h0⟩
  obtain ⟨Z, V, c, hZ0, hat, hψ, hst, hsp, hlo, hhi⟩ := Nat.find_spec hex
  have hmin : ∀ m', m' < Nat.find hex → ¬ C.Cand lo hi m' := fun m' h => Nat.find_min hex h
  generalize Nat.find hex = m at hat hψ hsp hhi hmin
  have hstrip := C.inStrip_chain hZ0 hat
  have hhole : ∀ k, 1 ≤ k → k ≤ m → (Z k).2 ≠ C.S.hIn ∧ (Z k).2 ≠ C.S.hOut := by
    intro k hk1 hkm
    constructor
    · intro hin
      refine hmin (m - k) (by omega) ⟨fun j => Z (j + k), fun j => V (j + k), c + k, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_⟩
      · show τ.InStrip C.S (Z (0 + k))
        rw [zero_add]; exact hstrip k (by omega)
      · intro j hj
        have h := hat (j + k) (by omega)
        show τ.AtV C.S (Z (j + k)) (V (j + k)) ∧ τ.AtV C.S (Z (j + 1 + k)) (V (j + k))
        rw [show j + 1 + k = j + k + 1 by omega]
        exact h
      · intro j hj
        show C.ψ (Z (j + k)).1 = c + k + j
        rw [hψ (j + k) (by omega)]
        push_cast; ring
      · show (Z (0 + k)).2 = C.S.hIn
        rw [zero_add]; exact hin
      · show (Z (m - k + 1 + k)).2 = C.S.hOut
        rw [show m - k + 1 + k = m + 1 by omega]; exact hsp
      · omega
      · have : ((m - k : ℕ) : ℤ) = m - k := Nat.cast_sub hkm
        rw [this]; linarith
    · intro hout
      refine hmin (k - 1) (by omega) ⟨Z, V, c, hZ0, fun j hj => hat j (by omega),
        fun j hj => hψ j (by omega), hst, ?_, hlo, ?_⟩
      · rw [show k - 1 + 1 = k by omega]; exact hout
      · have : ((k - 1 : ℕ) : ℤ) = k - 1 := by
          rw [Nat.cast_sub (by omega)]; rfl
        rw [this]
        have : (k : ℤ) ≤ m := by exact_mod_cast hkm
        linarith
  have hR0 : ∀ k ≤ m, ∀ i, M.vert (V k).1 = C.S.vertex i → (V k).1 ∉ C.S.sector i → k = 0 := by
    intro k hkm i hv hs
    by_contra hk0
    have hDk : τ.InStripD C.S (V k) := AtV.inStripD C.hS (hstrip k (by omega)) (hat k hkm).1
    have hsv := C.sameSV_inC hv hs
    have hat0 : τ.AtV C.S (τ.ccf C.S (C.S.inC i, (V k).2)) (V k) := (atV_ccf _).congr hsv.symm
    have hval := (C.rcopy_vals hv hs (hat k hkm).1 (hat k hkm).2
      (by rw [hψ k (by omega), hψ (k + 1) (by omega)]; push_cast; ring)).2
    refine hmin (m - k) (by omega) ⟨fun j => if j = 0 then τ.ccf C.S (C.S.inC i, (V k).2)
      else Z (j + k), fun j => V (j + k), c + k, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only
      rw [if_pos rfl]
      exact AtV.inStrip C.hS hDk hat0
    · intro j hj
      dsimp only
      rcases Nat.eq_zero_or_pos j with rfl | hjp
      · rw [if_pos rfl, zero_add, if_neg (show (1 : ℕ) ≠ 0 by omega)]
        refine ⟨hat0, ?_⟩
        rw [add_comm]; exact (hat k hkm).2
      · rw [if_neg (show j ≠ 0 by omega), if_neg (show j + 1 ≠ 0 by omega)]
        have h := hat (j + k) (by omega)
        rw [show j + 1 + k = j + k + 1 by omega]
        exact h
    · intro j hj
      dsimp only
      rcases Nat.eq_zero_or_pos j with rfl | hjp
      · rw [if_pos rfl, hval, hψ k (by omega)]; push_cast; ring
      · rw [if_neg (show j ≠ 0 by omega), hψ (j + k) (by omega)]; push_cast; ring
    · dsimp only
      rw [if_pos rfl]
      exact C.ccf_inC_snd _ i
    · dsimp only
      rw [if_neg (show m - k + 1 ≠ 0 by omega), show m - k + 1 + k = m + 1 by omega]
      exact hsp
    · omega
    · have : ((m - k : ℕ) : ℤ) = m - k := Nat.cast_sub hkm
      rw [this]; linarith
  have hLm : ∀ k ≤ m, ∀ i, (V k).1 ∈ C.S.sector i → k = m := by
    intro k hkm i hs
    by_contra hkm'
    have hDk : τ.InStripD C.S (V k) := AtV.inStripD C.hS (hstrip k (by omega)) (hat k hkm).1
    have hsv := C.sameSV_outC hs
    have hat1 : τ.AtV C.S (τ.ccf C.S (C.S.outC i, (V k).2)) (V k) := (atV_ccf _).congr hsv.symm
    have hval := (C.lcopy_vals hs (hat k hkm).1 (hat k hkm).2
      (by rw [hψ k (by omega), hψ (k + 1) (by omega)]; push_cast; ring)).2
    refine hmin k (by omega) ⟨fun j => if j = k + 1 then τ.ccf C.S (C.S.outC i, (V k).2)
      else Z j, V, c, ?_, ?_, ?_, ?_, ?_, hlo, ?_⟩
    · dsimp only
      rw [if_neg (show (0 : ℕ) ≠ k + 1 by omega)]
      exact hZ0
    · intro j hj
      dsimp only
      rw [if_neg (show j ≠ k + 1 by omega)]
      rcases Nat.lt_or_ge j k with hjk | hjk
      · rw [if_neg (show j + 1 ≠ k + 1 by omega)]
        exact hat j (by omega)
      · obtain rfl : j = k := by omega
        rw [if_pos rfl]
        exact ⟨(hat j hkm).1, hat1⟩
    · intro j hj
      dsimp only
      by_cases hjk : j = k + 1
      · subst hjk
        rw [if_pos rfl, hval, hψ (k + 1) (by omega)]
      · rw [if_neg hjk]
        exact hψ j (by omega)
    · dsimp only
      rw [if_neg (show (0 : ℕ) ≠ k + 1 by omega)]
      exact hst
    · dsimp only
      rw [if_pos rfl]
      exact C.ccf_outC_snd _ i
    · have : (k : ℤ) < m := by exact_mod_cast (show k < m by omega)
      linarith
  have hmn : m + 1 ≤ C.n := by
    have : ((m + 1 : ℕ) : ℤ) ≤ C.n := by push_cast; linarith
    exact_mod_cast this
  exact ⟨⟨m, Z, V, c, hZ0, fun k hk => (hat k hk).1, fun k hk => (hat k hk).2, hψ, hmn, hst, hsp,
    hhole, hR0, hLm⟩, hlo, hhi⟩
lemma walk_ψ_lip {X Y : τ.SFace C.S} (p : (τ.stripGraph C.S).Walk X Y) :
    ∀ d i, i + d ≤ p.length → |C.ψ (p.getVert (i + d)).1 - C.ψ (p.getVert i).1| ≤ d := by
  intro d
  induction d with
  | zero => intro i _; simp
  | succ d ih =>
    intro i hi
    have h1 := ih i (by omega)
    have h2 := C.ψ_adj (p.adj_getVert_succ (i := i + d) (by omega))
    rw [show i + (d + 1) = i + d + 1 by omega]
    rw [abs_le] at h1 h2 ⊢
    push_cast
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
theorem cand_of_walk {u v : ℤ} (huv : v < u)
    (p : (τ.stripGraph C.S).Walk (τ.lGap C.S u) (τ.rGap C.S C.T (v - det (τ.cls C.A) C.T)))
    (hp : (p.length : ℤ) ≤ u - v) : C.Cand v u (p.length - 1) := by
  classical
  set ℓ := p.length with hℓ
  have hlip := C.walk_ψ_lip p
  have hψ0 : C.ψ (p.getVert 0).1 = u := by rw [p.getVert_zero, C.hψL]
  have hψℓ : C.ψ (p.getVert ℓ).1 = v := by
    rw [hℓ, p.getVert_length, C.ψ_rGap]; ring
  have hℓpos : 1 ≤ ℓ := by
    by_contra h0
    have h0' : ℓ = 0 := by omega
    rw [h0'] at hψℓ
    rw [hψ0] at hψℓ
    omega
  have hval : ∀ k ≤ ℓ, C.ψ (p.getVert (ℓ - k)).1 = v + k := by
    intro k hk
    have h1 := hlip (ℓ - k) 0 (by omega)
    have h2 := hlip k (ℓ - k) (by omega)
    rw [zero_add, hψ0] at h1
    rw [show ℓ - k + k = ℓ by omega, hψℓ] at h2
    rw [abs_le] at h1 h2
    have hc : ((ℓ - k : ℕ) : ℤ) = ℓ - k := Nat.cast_sub hk
    rw [hc] at h1
    apply le_antisymm <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hV : ∀ k, ∃ w : D × ℤ × ℤ, k < ℓ →
      τ.AtV C.S (p.getVert (ℓ - k)) w ∧ τ.AtV C.S (p.getVert (ℓ - (k + 1))) w := by
    intro k
    by_cases hk : k < ℓ
    · have hadj := p.adj_getVert_succ (i := ℓ - (k + 1)) (by omega)
      rw [show ℓ - (k + 1) + 1 = ℓ - k by omega] at hadj
      obtain ⟨w, h1, h2⟩ := exists_atV_of_adj hadj
      exact ⟨w, fun _ => ⟨h2, h1⟩⟩
    · exact ⟨τ.sBase C.S, fun h => absurd h hk⟩
  choose V hV using hV
  refine ⟨fun k => p.getVert (ℓ - k), V, v, ?_, fun k hk => hV k (by omega), ?_, ?_, ?_, le_rfl, ?_⟩
  · show τ.InStrip C.S (p.getVert (ℓ - 0))
    rw [Nat.sub_zero, hℓ, p.getVert_length]
    exact C.hR _
  · intro k hk
    exact hval k (by omega)
  · show (p.getVert (ℓ - 0)).2 = C.S.hIn
    rw [Nat.sub_zero, hℓ, p.getVert_length]
    exact rGap_snd C.hS _ _
  · show (p.getVert (ℓ - (ℓ - 1 + 1))).2 = C.S.hOut
    rw [show ℓ - (ℓ - 1 + 1) = 0 by omega, p.getVert_zero]
    exact lGap_snd C.hS _
  · have : ((ℓ - 1 : ℕ) : ℤ) = ℓ - 1 := by rw [Nat.cast_sub hℓpos]; rfl
    rw [this]; linarith
end BlueCtx
end GNW.CMap.TorusCoords
end

-- === MOD 221: GNW.TorusFiveBlueArcProj ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
namespace BlueCtx
variable {τ : M.TorusCoords} {C : BlueCtx τ}
lemma eq_of_eq_add_mul {a b t N : ℤ} (hN : 0 < N) (h : a = b + t * N) (hab : |a - b| < N) :
    a = b := by
  rw [abs_lt] at hab
  rcases lt_trichotomy t 0 with ht | ht | ht
  · have : t * N ≤ -N := by nlinarith
    linarith
  · subst ht; simpa using h
  · have : N ≤ t * N := by nlinarith
    linarith
lemma hIn_ne_hOut (C : BlueCtx τ) : C.S.hIn ≠ C.S.hOut :=
  VFCurve.cut_cornerFace_inC_ne_outC C.hS 0 0
namespace BStrip
variable (B : C.BStrip)
lemma inStrip : ∀ k ≤ B.m + 1, τ.InStrip C.S (B.Z k) :=
  C.inStrip_chain B.inStrip0 fun k hk => ⟨B.atL k hk, B.atR k hk⟩
lemma inStripD {k : ℕ} (hk : k ≤ B.m) : τ.InStripD C.S (B.V k) :=
  AtV.inStripD C.hS (B.inStrip k (by omega)) (B.atL k hk)
lemma up_succ {k : ℕ} (hk : k ≤ B.m) : C.ψ (B.Z (k + 1)).1 = C.ψ (B.Z k).1 + 1 := by
  rw [B.up k (by omega), B.up (k + 1) (by omega)]; push_cast; ring
lemma face_inj {k k' : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ B.m) (hk1' : 1 ≤ k') (hk' : k' ≤ B.m)
    (h : (B.Z k).2 = (B.Z k').2) : k = k' := by
  obtain ⟨t, ht⟩ := C.face_shift (B.inStrip k (by omega)) (B.inStrip k' (by omega)) h
    (B.hole k hk1 hk).1 (B.hole k hk1 hk).2
  have e := congrArg (fun X : τ.SFace C.S => C.ψ X.1) ht
  simp only [C.ψ_sshift, B.up k (by omega), B.up k' (by omega)] at e
  have hm := B.hm
  have : (k' : ℤ) = k := by
    refine eq_of_eq_add_mul (N := (C.n : ℤ) + 1) (t := t) (by positivity) (by linarith) ?_
    rw [abs_lt]; constructor <;> omega
  exact_mod_cast this.symm
lemma vert_inj {k k' : ℕ} (hk : k ≤ B.m) (hk' : k' ≤ B.m)
    (h : C.S.cut.vert (B.V k).1 = C.S.cut.vert (B.V k').1) : k = k' := by
  obtain ⟨t, ht⟩ := C.vert_shift (B.inStripD hk) (B.inStripD hk') h
  have h1 : τ.AtV C.S (τ.sshift C.S (t • τ.curveCls C.S) (B.Z k)) (B.V k') :=
    ((B.atL k hk).translate _).congr ht
  have h2 : τ.AtV C.S (τ.sshift C.S (t • τ.curveCls C.S) (B.Z (k + 1))) (B.V k') :=
    ((B.atR k hk).translate _).congr ht
  have e2 := C.ψ_atV h2 (B.atL k' hk')
  have e3 := C.ψ_atV h1 (B.atR k' hk')
  rw [C.ψ_sshift, B.up (k + 1) (by omega), B.up k' (by omega)] at e2
  rw [C.ψ_sshift, B.up k (by omega), B.up (k' + 1) (by omega)] at e3
  rw [abs_le] at e2 e3
  push_cast at e2 e3
  have hm := B.hm
  have : (k' : ℤ) = k := by
    refine eq_of_eq_add_mul (N := (C.n : ℤ) + 1) (t := t) (by positivity)
      (by linarith [e2.2, e3.1]) ?_
    rw [abs_lt]; constructor <;> omega
  exact_mod_cast this.symm
public def RC (k : ℕ) (i : Fin (C.n + 1)) : Prop :=
  M.vert (B.V k).1 = C.S.vertex i ∧ (B.V k).1 ∉ C.S.sector i
public def PSpec (k : ℕ) (P : D × ℤ × ℤ) : Prop :=
  SameSV C.S (B.V k) P ∧ ((∃ i, B.RC k i ∧ P.1 = C.S.inC i) ∨
    ((∀ i, ¬ B.RC k i) ∧ (∀ j, P.1 ≠ C.S.inC j ∧ P.1 ≠ C.S.outC j) ∧ τ.scf C.S P = B.Z k))
public def OSpec (k : ℕ) (O : D × ℤ × ℤ) : Prop :=
  SameSV C.S (B.V k) O ∧ ((∃ i, (B.V k).1 ∈ C.S.sector i ∧ O.1 = C.S.outC i) ∨
    ((∀ i, (B.V k).1 ∉ C.S.sector i) ∧ (∀ j, O.1 ≠ C.S.inC j ∧ O.1 ≠ C.S.outC j) ∧
      τ.ccf C.S O = B.Z (k + 1)))
lemma exists_P {k : ℕ} (hk : k ≤ B.m) : ∃ P, B.PSpec k P := by
  by_cases h : ∃ i, B.RC k i
  · obtain ⟨i, hi⟩ := h
    exact ⟨(C.S.inC i, (B.V k).2), C.sameSV_inC hi.1 hi.2, Or.inl ⟨i, hi, rfl⟩⟩
  · have hn : ∀ i, ¬ B.RC k i := fun i hi => h ⟨i, hi⟩
    have hnc0 : ∀ q : D × ℤ × ℤ, SameSV C.S (B.V k) q → C.S.cut.cornerFace q.1 = (B.Z k).2 →
        ∀ j, q.1 ≠ C.S.inC j ∧ q.1 ≠ C.S.outC j := by
      intro q hq hc j
      refine ⟨fun hj => hn j (C.inC_corner hq hj), fun hj => ?_⟩
      rw [hj, VFCurve.cut_cornerFace_outC C.hS j 0] at hc
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact C.hIn_ne_hOut (B.start.symm.trans hc.symm)
      · exact (B.hole k hk0 hk).2 hc.symm
    obtain ⟨q, hq, hnc, hscf, -⟩ := C.exists_noncut (B.atL k hk) hnc0
    exact ⟨q, hq, Or.inr ⟨hn, hnc, hscf⟩⟩
lemma exists_O {k : ℕ} (hk : k ≤ B.m) : ∃ O, B.OSpec k O := by
  by_cases h : ∃ i, (B.V k).1 ∈ C.S.sector i
  · obtain ⟨i, hi⟩ := h
    exact ⟨(C.S.outC i, (B.V k).2), C.sameSV_outC hi, Or.inl ⟨i, hi, rfl⟩⟩
  · have hn : ∀ i, (B.V k).1 ∉ C.S.sector i := fun i hi => h ⟨i, hi⟩
    have hnc0 : ∀ q : D × ℤ × ℤ, SameSV C.S (B.V k) q →
        C.S.cut.cornerFace q.1 = (B.Z (k + 1)).2 → ∀ j, q.1 ≠ C.S.inC j ∧ q.1 ≠ C.S.outC j := by
      intro q hq hc j
      refine ⟨fun hj => ?_, fun hj => hn j (C.outC_corner hq hj)⟩
      rw [hj, VFCurve.cut_cornerFace_inC C.hS j 0] at hc
      rcases Nat.lt_or_ge k B.m with hkm | hkm
      · exact (B.hole (k + 1) (by omega) (by omega)).1 hc.symm
      · have hkm' : k = B.m := by omega
        rw [hkm'] at hc
        exact C.hIn_ne_hOut (hc.trans B.stop)
    obtain ⟨q, hq, hnc, -, hccf⟩ := C.exists_noncut (B.atR k hk) hnc0
    exact ⟨q, hq, Or.inr ⟨hn, hnc, hccf⟩⟩
lemma exists_PO : ∃ P O : ℕ → D × ℤ × ℤ, ∀ k ≤ B.m, B.PSpec k (P k) ∧ B.OSpec k (O k) := by
  have h : ∀ k, ∃ PO : (D × ℤ × ℤ) × (D × ℤ × ℤ), k ≤ B.m → B.PSpec k PO.1 ∧ B.OSpec k PO.2 := by
    intro k
    by_cases hk : k ≤ B.m
    · obtain ⟨P, hP⟩ := B.exists_P hk
      obtain ⟨O, hO⟩ := B.exists_O hk
      exact ⟨(P, O), fun _ => ⟨hP, hO⟩⟩
    · exact ⟨(B.V 0, B.V 0), fun h => absurd h hk⟩
  choose PO hPO using h
  exact ⟨fun k => (PO k).1, fun k => (PO k).2, fun k hk => hPO k hk⟩
lemma not_rc_of_mem {k : ℕ} {i i' : Fin (C.n + 1)} (hi : B.RC k i)
    (hi' : (B.V k).1 ∈ C.S.sector i') : False := by
  have hv : C.S.vertex i' = C.S.vertex i := (VFCurve.mem_sector_vert hi').symm.trans hi.1
  have hii : i' = i := C.hS.1 hv
  exact hi.2 (hii ▸ hi')
open Classical in
lemma sector_sum {k : ℕ} (hk : k ≤ B.m) {P O : D × ℤ × ℤ} (hP : B.PSpec k P)
    (hO : B.OSpec k O) :
    ∑ d ∈ C.S.cut.sectorOf P.1 O.1, M.flow C.A d = if ∃ i, B.RC k i then 0 else 1 := by
  obtain ⟨hPv, hP'⟩ := hP
  obtain ⟨hOv, hO'⟩ := hO
  set z := (B.V k).2 with hz
  have hPz : P = (P.1, z) := Prod.ext rfl hPv.1.symm
  have hOz : O = (O.1, z) := Prod.ext rfl hOv.1.symm
  have hψZ := B.up_succ hk
  let G : D → ℤ := fun c => C.ψ (τ.cover.cornerFace (c, z))
  have hG : ∀ c, G (M.σ c) = G c + M.flow C.A (M.σ c) := fun c => C.hψ.rot (c, z)
  have hPO : M.vert P.1 = M.vert O.1 := hPv.vert.symm.trans hOv.vert
  rcases hP' with ⟨i, hi, hPi⟩ | ⟨hnR, hPnc, hPs⟩
  ·
    rw [if_pos ⟨i, hi⟩]
    rcases hO' with ⟨i', hi', -⟩ | ⟨-, -, hOc⟩
    · exact (B.not_rc_of_mem hi hi').elim
    have hOv' : M.vert O.1 = C.S.vertex i ∧ O.1 ∉ C.S.sector i :=
      C.inC_corner (hOv.symm.trans (C.sameSV_inC hi.1 hi.2)) rfl
    rw [hPi, VFCurve.cut_sectorOf_inC_left C.hS i hOv'.1 hOv'.2,
      M.sum_sectorOf_eq (Q := G) hG ((M.vert_eq_iff _ _).1 ((VFCurve.vert_outC C.S i).trans hOv'.1.symm))]
    show C.ψ (τ.cover.cornerFace (O.1, z)) - C.ψ (τ.cover.cornerFace (C.S.outC i, z)) = 0
    have e1 : τ.cover.cornerFace (O.1, z) = (B.Z (k + 1)).1 := by
      rw [← hOc, ccf_fst, ← hOz]
    have e2 : C.ψ (τ.cover.cornerFace (C.S.outC i, z)) = C.ψ (B.Z (k + 1)).1 := by
      rw [← C.scf_inC_fst]
      exact (C.rcopy_vals hi.1 hi.2 (B.atL k hk) (B.atR k hk) hψZ).1
    rw [e1, e2]; ring
  ·
    rw [if_neg (by rintro ⟨i, hi⟩; exact hnR i hi)]
    have hPfst : τ.cover.cornerFace (P.1, z) = (B.Z k).1 := by
      rw [← hPs, scf_eq_ccf hPnc, ccf_fst, ← hPz]
    rcases hO' with ⟨i, hi, hOi⟩ | ⟨hnL, -, hOc⟩
    ·
      have hPsec : P.1 ∈ C.S.sector i :=
        C.outC_corner (u := P) (q := (C.S.outC i, z)) (hPv.symm.trans (C.sameSV_outC hi)) rfl
      have hPv' : M.vert P.1 = M.vert (C.S.outC i) :=
        (VFCurve.mem_sector_vert hPsec).trans (VFCurve.vert_outC C.S i).symm
      rw [hOi, VFCurve.cut_sectorOf_outC_right C.hS i hPsec (hPnc i).2,
        M.sum_sectorOf_eq (Q := G) hG ((M.vert_eq_iff _ _).1 hPv')]
      show C.ψ (τ.cover.cornerFace (C.S.outC i, z)) - C.ψ (τ.cover.cornerFace (P.1, z)) = 1
      have e : τ.cover.cornerFace (C.S.outC i, z) = (τ.ccf C.S (C.S.outC i, z)).1 :=
        (ccf_fst _).symm
      rw [hPfst, e, (C.lcopy_vals hi (B.atL k hk) (B.atR k hk) hψZ).2, hψZ]; ring
    ·
      have hnS : ∀ i, M.vert P.1 ≠ C.S.vertex i := by
        intro i hi
        have hvi : M.vert (B.V k).1 = C.S.vertex i := hPv.vert.trans hi
        by_cases hs : (B.V k).1 ∈ C.S.sector i
        · exact hnL i hs
        · exact hnR i ⟨hvi, hs⟩
      rw [VFCurve.cut_sectorOf_of_not hnS hPO,
        M.sum_sectorOf_eq (Q := G) hG ((M.vert_eq_iff _ _).1 hPO)]
      show C.ψ (τ.cover.cornerFace (O.1, z)) - C.ψ (τ.cover.cornerFace (P.1, z)) = 1
      have hOfst : τ.cover.cornerFace (O.1, z) = (B.Z (k + 1)).1 := by
        rw [← hOc, ccf_fst, ← hOz]
      rw [hPfst, hOfst, hψZ]; ring
variable {B} {P O : ℕ → D × ℤ × ℤ} (hPO : ∀ k ≤ B.m, B.PSpec k (P k) ∧ B.OSpec k (O k))
include hPO
lemma P_rc {k : ℕ} (hk : k ≤ B.m) {i : Fin (C.n + 1)} (hi : B.RC k i) : (P k).1 = C.S.inC i := by
  rcases (hPO k hk).1.2 with ⟨i', hi', hPi'⟩ | ⟨hnR, -, -⟩
  · have : i' = i := C.hS.1 (hi'.1.symm.trans hi.1)
    rw [hPi', this]
  · exact (hnR i hi).elim
lemma O_lc {k : ℕ} (hk : k ≤ B.m) {i : Fin (C.n + 1)} (hi : (B.V k).1 ∈ C.S.sector i) :
    (O k).1 = C.S.outC i := by
  rcases (hPO k hk).2.2 with ⟨i', hi', hOi'⟩ | ⟨hnL, -, -⟩
  · have : i' = i := C.hS.1 ((VFCurve.mem_sector_vert hi').symm.trans (VFCurve.mem_sector_vert hi))
    rw [hOi', this]
  · exact (hnL i hi).elim
lemma P_cf {k : ℕ} (hk : k ≤ B.m) (hk1 : 1 ≤ k) : C.S.cut.cornerFace (P k).1 = (B.Z k).2 := by
  rcases (hPO k hk).1.2 with ⟨i, hi, -⟩ | ⟨-, -, hPs⟩
  · have := B.rcopy0 k hk i hi.1 hi.2
    omega
  · rw [← hPs, scf_snd]
lemma P0_cf : C.S.cut.cornerFace (P 0).1 = C.S.hIn := by
  rcases (hPO 0 (Nat.zero_le _)).1.2 with ⟨i, -, hPi⟩ | ⟨-, -, hPs⟩
  · rw [hPi]; exact VFCurve.cut_cornerFace_inC C.hS i 0
  · rw [← B.start, ← hPs, scf_snd]
lemma O_cf {k : ℕ} (hk : k < B.m) : C.S.cut.cornerFace (O k).1 = (B.Z (k + 1)).2 := by
  rcases (hPO k hk.le).2.2 with ⟨i, hi, -⟩ | ⟨-, -, hOc⟩
  · have := B.lcopym k hk.le i hi
    omega
  · rw [← hOc, ccf_snd]
lemma Om_cf : C.S.cut.cornerFace (O B.m).1 = C.S.hOut := by
  rcases (hPO B.m le_rfl).2.2 with ⟨i, -, hOi⟩ | ⟨-, -, hOc⟩
  · rw [hOi]; exact VFCurve.cut_cornerFace_outC C.hS i 0
  · rw [← B.stop, ← hOc, ccf_snd]
lemma PO_ne {k : ℕ} (hk : k ≤ B.m) : (P k).1 ≠ (O k).1 := by
  obtain ⟨⟨hPv, hP'⟩, ⟨hOv, hO'⟩⟩ := hPO k hk
  rcases hP' with ⟨i, -, hPi⟩ | ⟨-, hPnc, hPs⟩
  · rcases hO' with ⟨i', -, hOi'⟩ | ⟨-, hOnc, -⟩
    · rw [hPi, hOi']; exact VFCurve.inC_ne_outC C.hS i i'
    · rw [hPi]; exact fun h => (hOnc i).1 h.symm
  · rcases hO' with ⟨i', -, hOi'⟩ | ⟨-, -, hOc⟩
    · rw [hOi']; exact (hPnc i').2
    · intro h
      have hPO : P k = O k := Prod.ext h (hPv.1.symm.trans hOv.1)
      have e : B.Z k = B.Z (k + 1) := by
        rw [← hPs, scf_eq_ccf hPnc, hPO, hOc]
      have := B.up_succ hk
      rw [← e] at this
      omega
lemma same_vertex {k : ℕ} (hk : k ≤ B.m) : C.S.cut.σ.SameCycle (P k).1 (O k).1 :=
  (hPO k hk).1.1.2.symm.trans (hPO k hk).2.1.2
public noncomputable def arc : C.S.cut.VFArc C.S.hIn C.S.hOut B.m where
  inC k := (P k).1
  outC k := (O k).1
  same_vertex k := same_vertex hPO k.is_le
  ne k := PO_ne hPO k.is_le
  start := by
    show C.S.cut.cornerFace (P ((0 : Fin (B.m + 1)) : ℕ)).1 = C.S.hIn
    rw [Fin.val_zero]; exact P0_cf hPO
  stop := by
    show C.S.cut.cornerFace (O ((Fin.last B.m) : ℕ)).1 = C.S.hOut
    rw [Fin.val_last]; exact Om_cf hPO
  same_face i := by
    show C.S.cut.cornerFace (O (i.castSucc : ℕ)).1 = C.S.cut.cornerFace (P (i.succ : ℕ)).1
    rw [Fin.coe_castSucc, Fin.val_succ, O_cf hPO i.isLt, P_cf hPO (by omega) (by omega)]
lemma arc_inC (k : Fin (B.m + 1)) : (arc hPO).inC k = (P k).1 := rfl
lemma arc_outC (k : Fin (B.m + 1)) : (arc hPO).outC k = (O k).1 := rfl
lemma arc_vertex (k : Fin (B.m + 1)) : (arc hPO).vertex k = C.S.cut.vert (B.V k).1 :=
  ((hPO k k.is_le).1.1.cut_vert).symm
lemma arc_innerFace (k : Fin B.m) : (arc hPO).innerFace k = (B.Z (k + 1)).2 := by
  show C.S.cut.cornerFace (O (k.castSucc : ℕ)).1 = _
  rw [Fin.coe_castSucc, O_cf hPO k.isLt]
lemma arc_simple : (arc hPO).IsSimple := by
  refine ⟨fun k k' h => ?_, fun i j h => ?_, fun i => ⟨?_, ?_⟩, C.hIn_ne_hOut⟩
  · rw [arc_vertex, arc_vertex] at h
    exact Fin.ext (B.vert_inj k.is_le k'.is_le h)
  · rw [arc_innerFace, arc_innerFace] at h
    have := B.face_inj (by omega) (by have := i.isLt; omega) (by omega) (by have := j.isLt; omega) h
    exact Fin.ext (by omega)
  · rw [arc_innerFace]; exact (B.hole _ (by omega) (by have := i.isLt; omega)).1
  · rw [arc_innerFace]; exact (B.hole _ (by omega) (by have := i.isLt; omega)).2
public noncomputable def cylArc : CylArc C.S where
  m := B.m
  bL := C.S.hIn
  bR := C.S.hOut
  arc := arc hPO
  simple := arc_simple hPO
  holes := Or.inr ⟨rfl, rfl⟩
  inner k hk0 hkm i hi := by
    rw [arc_inC] at hi
    have hv : M.vert (B.V k).1 = C.S.vertex i := (hPO k k.is_le).1.1.vert.trans hi
    by_cases hs : (B.V k).1 ∈ C.S.sector i
    · have := B.lcopym k k.is_le i hs
      omega
    · have := B.rcopy0 k k.is_le i hv hs
      omega
  start i hi := by
    have hP0 : (arc hPO).inC 0 = (P 0).1 := by rw [arc_inC, Fin.val_zero]
    rw [hP0] at hi ⊢
    have hv : M.vert (B.V 0).1 = C.S.vertex i := (hPO 0 (Nat.zero_le _)).1.1.vert.trans hi
    by_cases hs : (B.V 0).1 ∈ C.S.sector i
    · have hm0 : 0 = B.m := B.lcopym 0 (Nat.zero_le _) i hs
      refine Or.inr (Or.inr ⟨hm0.symm, Or.inr ?_⟩)
      rw [arc_outC, Fin.val_last, ← hm0]
      exact O_lc hPO (Nat.zero_le _) hs
    · exact Or.inl (P_rc hPO (Nat.zero_le _) ⟨hv, hs⟩)
  stop i hi := by
    have hOm : (arc hPO).outC (Fin.last B.m) = (O B.m).1 := by rw [arc_outC, Fin.val_last]
    rw [hOm] at hi ⊢
    have hv : M.vert (B.V B.m).1 = C.S.vertex i := (hPO B.m le_rfl).2.1.vert.trans hi
    by_cases hs : (B.V B.m).1 ∈ C.S.sector i
    · exact Or.inr (Or.inl (O_lc hPO le_rfl hs))
    · have hm0 : B.m = 0 := B.rcopy0 B.m le_rfl i hv hs
      refine Or.inr (Or.inr ⟨hm0, Or.inl ?_⟩)
      rw [arc_inC, Fin.val_zero]
      have hv0 : B.RC 0 i := by rw [hm0] at hv hs; exact ⟨hv, hs⟩
      exact P_rc hPO (Nat.zero_le _) hv0
lemma cylArc_sector (k : Fin ((cylArc hPO).m + 1)) :
    (cylArc hPO).sector k = C.S.cut.sectorOf (P k).1 (O k).1 := rfl
open Classical in
theorem cylArc_apos : (cylArc hPO).APos C.A := by
  have key : ∀ k : Fin (B.m + 1),
      (∀ d ∈ C.S.cut.sectorOf (P k).1 (O k).1, M.vert d = M.vert (P k).1) ∧
      ∑ d ∈ C.S.cut.sectorOf (P k).1 (O k).1, M.flow C.A d =
        if ∃ i, B.RC k i then 0 else 1 := fun k =>
    ⟨fun d hd => VFCurve.vert_eq_of_cut_vert_eq (C.S.cut.vert_of_mem_sectorOf hd),
      B.sector_sum k.is_le (hPO k k.is_le).1 (hPO k k.is_le).2⟩
  have hRA : ∀ (k : Fin (B.m + 1)) (i : Fin (C.n + 1)), B.RC k i → ∀ d ∈ C.A,
      C.S.cut.vert d = C.S.cut.vert (P k).1 → False := by
    intro k i hi d hd hdv
    rw [P_rc hPO k.is_le hi] at hdv
    obtain ⟨hdv', hds⟩ := (VFCurve.cut_vert_eq_inC_iff C.hS i d).1 hdv
    exact hds ((tight_local C.hτ C.hA C.S C.hSA i).2.1 d hd hdv')
  refine ⟨fun k d hd hdv => ?_, fun k e he hev => ?_, fun k hk => ?_⟩
  ·
    change C.S.cut.vert d = C.S.cut.vert (P k).1 at hdv
    rw [cylArc_sector]
    obtain ⟨hK, hsum⟩ := key k
    by_cases hR : ∃ i, B.RC k i
    · obtain ⟨i, hi⟩ := hR
      exact (hRA k i hi d hd hdv).elim
    · rw [if_neg hR] at hsum
      exact (C.hA.of_flow_sum_one hK hsum).1 d hd (VFCurve.vert_eq_of_cut_vert_eq hdv)
  ·
    change C.S.cut.vert (M.α e) = C.S.cut.vert (P k).1 at hev
    rw [cylArc_sector]
    obtain ⟨hK, hsum⟩ := key k
    by_cases hR : ∃ i, B.RC k i
    · obtain ⟨i, hi⟩ := hR
      rw [if_pos ⟨i, hi⟩] at hsum
      refine of_flow_sum_zero (fun d hd hdA => ?_) hsum e he
      exact hRA k i hi d hdA (C.S.cut.vert_of_mem_sectorOf hd)
    · rw [if_neg hR] at hsum
      exact (C.hA.of_flow_sum_one hK hsum).2 e he (VFCurve.vert_eq_of_cut_vert_eq hev)
  ·
    change ∀ i, M.vert (P k).1 ≠ C.S.vertex i at hk
    obtain ⟨-, hsum⟩ := key k
    have hR : ¬ ∃ i, B.RC k i := by
      rintro ⟨i, hi⟩
      exact hk i ((hPO k k.is_le).1.1.vert.symm.trans hi.1)
    rw [if_neg hR, flow_sum_eq_card_sub] at hsum
    obtain ⟨d, hd⟩ : ((C.S.cut.sectorOf (P k).1 (O k).1).filter (· ∈ C.A)).Nonempty := by
      rw [← Finset.card_pos]; omega
    rw [Finset.mem_filter] at hd
    exact ⟨d, hd.2, C.S.cut.vert_of_mem_sectorOf hd.1⟩
end BStrip
end BlueCtx
end GNW.CMap.TorusCoords
end

-- === MOD 222: GNW.TorusFiveBlueArc ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
public structure BlueArc {τ : M.TorusCoords} (A : Finset D) (ψ : τ.cover.Face → ℤ) (T : ℤ × ℤ) {n : ℕ}
    (S : M.VFCurve n) (u v : ℤ) where
  CA : CylArc S
  Z : ℕ → τ.SFace S
  V : ℕ → D × ℤ × ℤ
  c : ℤ
  v0 : ℤ
  u0 : ℤ
  apos : CA.APos A
  bL : CA.bL = S.hIn
  bR : CA.bR = S.hOut
  v_le_c : v ≤ c
  c_le_v0 : c ≤ v0
  v0_le_u0 : v0 ≤ u0
  u0_le : u0 ≤ c + CA.m + 1
  le_u : c + CA.m + 1 ≤ u
  a0_eq : (CA.a0 : ℤ) = u0 - v0
  inStrip : ∀ k ≤ CA.m + 1, τ.InStrip S (Z k)
  ψZ : ∀ k ≤ CA.m + 1, ψ (Z k).1 = c + k
  Z0 : Z 0 = τ.rGap S T (c - det (τ.cls A) T)
  Zm : Z (CA.m + 1) = τ.lGap S (c + CA.m + 1)
  atL : ∀ k ≤ CA.m, τ.AtV S (Z k) (V k)
  atR : ∀ k ≤ CA.m, τ.AtV S (Z (k + 1)) (V k)
  inC_sv : ∀ k : Fin (CA.m + 1), SameSV S (V k) (CA.arc.inC k, (V k).2)
  outC_sv : ∀ k : Fin (CA.m + 1), SameSV S (V k) (CA.arc.outC k, (V k).2)
  inC_scf : ∀ k : Fin (CA.m + 1), 0 < (k : ℕ) → τ.scf S (CA.arc.inC k, (V k).2) = Z k
  outC_ccf : ∀ k : Fin (CA.m + 1), (k : ℕ) < CA.m →
    τ.ccf S (CA.arc.outC k, (V k).2) = Z ((k : ℕ) + 1)
  start : (v0 = c + 1 ∧ (CA.arc.inC 0, (V 0).2) = (S.inC (sIdx n (v0 - det (τ.cls A) T)),
      τ.sPos S (v0 - det (τ.cls A) T) + T)) ∨
    (v0 = c ∧ τ.scf S (CA.arc.inC 0, (V 0).2) = Z 0)
  stop : (u0 = c + CA.m ∧ (CA.arc.outC (Fin.last CA.m), (V CA.m).2) =
      (S.outC (sIdx n (u0 + 1)), τ.sPos S (u0 + 1))) ∨
    (u0 = c + CA.m + 1 ∧ τ.ccf S (CA.arc.outC (Fin.last CA.m), (V CA.m).2) = Z (CA.m + 1))
  pL : M.cornerFace (CA.arc.inC 0) = S.face (sIdx n (c - det (τ.cls A) T))
  pR : M.cornerFace (CA.arc.outC (Fin.last CA.m)) = S.face (sIdx n (c + CA.m + 1))
  inC_nc : ∀ k : Fin (CA.m + 1), 0 < (k : ℕ) → ∀ i, CA.arc.inC k ≠ S.inC i ∧ CA.arc.inC k ≠ S.outC i
  outC_nc : ∀ k : Fin (CA.m + 1), (k : ℕ) < CA.m → ∀ i,
    CA.arc.outC k ≠ S.inC i ∧ CA.arc.outC k ≠ S.outC i
  start_nc : v0 = c → ∀ i, CA.arc.inC 0 ≠ S.inC i ∧ CA.arc.inC 0 ≠ S.outC i
  stop_nc : u0 = c + CA.m + 1 → ∀ i,
    CA.arc.outC (Fin.last CA.m) ≠ S.inC i ∧ CA.arc.outC (Fin.last CA.m) ≠ S.outC i
namespace BlueCtx
variable {τ : M.TorusCoords} (C : BlueCtx τ)
lemma rGap_eq_ccf (k : ℤ) : τ.rGap C.S C.T k =
    τ.ccf C.S (C.S.inC (sIdx C.n (k + 1)), τ.sPos C.S (k + 1) + C.T) := by
  refine Prod.ext ?_ ?_
  · rw [rGap_fst, lGap_fst_eq]
    show τ.cover.face (shift C.T (M.σ (C.S.inC (sIdx C.n (k + 1))), τ.sPos C.S (k + 1))) =
      τ.cover.face (τ.cover.α (C.S.inC (sIdx C.n (k + 1)), τ.sPos C.S (k + 1) + C.T))
    rw [τ.cover.face_α_eq_face_σ]
    rfl
  · rw [rGap_snd C.hS]
    exact (VFCurve.cut_cornerFace_inC C.hS 0 _).trans (C.S.cut.cornerFace_eq _)
lemma lGap_eq_ccf (k : ℤ) : τ.lGap C.S k = τ.ccf C.S (C.S.outC (sIdx C.n k), τ.sPos C.S k) := rfl
lemma ccf_inC_inj {i i' : Fin (C.n + 1)} {z z' : ℤ × ℤ}
    (h : τ.ccf C.S (C.S.inC i, z) = τ.ccf C.S (C.S.inC i', z')) : i = i' ∧ z = z' := by
  have h1 : τ.cover.face (τ.cover.α (C.S.inC i, z)) = τ.cover.face (τ.cover.α (C.S.inC i', z')) :=
    congrArg Prod.fst h
  have hf := strip_cover_face_proj h1
  simp only [cover_α_apply] at hf
  rw [VFCurve.face_α_inC, VFCurve.face_α_inC] at hf
  have hii : i = i' := by
    have := C.hS.2 hf
    simpa using this
  subst hii
  have h2 := congrArg τ.cover.α (sr_eq_of_cover_face_eq h1 rfl)
  rw [τ.cover.α_α, τ.cover.α_α] at h2
  exact ⟨rfl, congrArg Prod.snd h2⟩
lemma ccf_outC_inj {i i' : Fin (C.n + 1)} {z z' : ℤ × ℤ}
    (h : τ.ccf C.S (C.S.outC i, z) = τ.ccf C.S (C.S.outC i', z')) : i = i' ∧ z = z' := by
  have h1 : τ.cover.face (τ.cover.α (C.S.outC i, z)) =
      τ.cover.face (τ.cover.α (C.S.outC i', z')) :=
    congrArg Prod.fst h
  have hf := strip_cover_face_proj h1
  simp only [cover_α_apply] at hf
  rw [VFCurve.face_α_outC, VFCurve.face_α_outC] at hf
  have hii : i = i' := C.hS.2 hf
  subst hii
  have h2 := congrArg τ.cover.α (sr_eq_of_cover_face_eq h1 rfl)
  rw [τ.cover.α_α, τ.cover.α_α] at h2
  exact ⟨rfl, congrArg Prod.snd h2⟩
namespace BStrip
variable {C} (B : C.BStrip)
lemma Z0_eq : B.Z 0 = τ.rGap C.S C.T (B.c - det (τ.cls C.A) C.T) := by
  obtain ⟨j, hj⟩ := C.rGap_of_hIn (B.inStrip 0 (by omega)) B.start
  have h := B.up 0 (by omega)
  rw [hj, C.ψ_rGap] at h
  rw [hj]
  congr 1
  push_cast at h
  linarith
lemma Zm_eq : B.Z (B.m + 1) = τ.lGap C.S (B.c + B.m + 1) := by
  obtain ⟨j, hj⟩ := C.lGap_of_hOut (B.inStrip (B.m + 1) le_rfl) B.stop
  have h := B.up (B.m + 1) le_rfl
  rw [hj, C.hψL] at h
  rw [hj]
  congr 1
  push_cast at h
  linarith
public noncomputable def P (k : ℕ) : D × ℤ × ℤ :=
  if hk : k ≤ B.m then Classical.choose (B.exists_P hk) else B.V 0
public noncomputable def O (k : ℕ) : D × ℤ × ℤ :=
  if hk : k ≤ B.m then Classical.choose (B.exists_O hk) else B.V 0
lemma hPO : ∀ k ≤ B.m, B.PSpec k (B.P k) ∧ B.OSpec k (B.O k) := by
  intro k hk
  refine ⟨?_, ?_⟩
  · unfold P; rw [dif_pos hk]; exact Classical.choose_spec (B.exists_P hk)
  · unfold O; rw [dif_pos hk]; exact Classical.choose_spec (B.exists_O hk)
public noncomputable def toCylArc : CylArc C.S := cylArc B.hPO
lemma P_eq {k : ℕ} (hk : k ≤ B.m) : B.P k = ((B.P k).1, (B.V k).2) :=
  Prod.ext rfl (B.hPO k hk).1.1.1.symm
lemma O_eq {k : ℕ} (hk : k ≤ B.m) : B.O k = ((B.O k).1, (B.V k).2) :=
  Prod.ext rfl (B.hPO k hk).2.1.1.symm
lemma P_scf {k : ℕ} (hk : k ≤ B.m) (hk1 : 1 ≤ k) : τ.scf C.S ((B.P k).1, (B.V k).2) = B.Z k := by
  rcases (B.hPO k hk).1.2 with ⟨i, hi, -⟩ | ⟨-, -, hPs⟩
  · have := B.rcopy0 k hk i hi.1 hi.2
    omega
  · rw [← B.P_eq hk]; exact hPs
lemma O_ccf {k : ℕ} (hk : k < B.m) :
    τ.ccf C.S ((B.O k).1, (B.V k).2) = B.Z (k + 1) := by
  rcases (B.hPO k hk.le).2.2 with ⟨i, hi, -⟩ | ⟨-, -, hOc⟩
  · have := B.lcopym k hk.le i hi
    omega
  · rw [← B.O_eq hk.le]; exact hOc
open Classical in
public noncomputable def v0 : ℤ := B.c + if ∃ i, B.RC 0 i then 1 else 0
open Classical in
public noncomputable def u0 : ℤ := B.c + B.m + 1 - if ∃ i, (B.V B.m).1 ∈ C.S.sector i then 1 else 0
lemma one_le_m (h0 : ∃ i, B.RC 0 i) (hm : ∃ i, (B.V B.m).1 ∈ C.S.sector i) : 1 ≤ B.m := by
  by_contra h
  have hm0 : B.m = 0 := by omega
  obtain ⟨i, hi⟩ := h0
  obtain ⟨i', hi'⟩ := hm
  rw [hm0] at hi'
  exact B.not_rc_of_mem hi hi'
lemma c_le_v0 : B.c ≤ B.v0 := by
  unfold v0; split_ifs <;> omega
lemma v0_le_u0 : B.v0 ≤ B.u0 := by
  unfold v0 u0
  split_ifs with h0 hm hm
  · have := B.one_le_m ‹_› ‹_›
    omega
  all_goals omega
lemma u0_le : B.u0 ≤ B.c + B.m + 1 := by
  unfold u0; split_ifs <;> omega
lemma start_eq :
    (B.v0 = B.c + 1 ∧ ((B.P 0).1, (B.V 0).2) = (C.S.inC (sIdx C.n (B.v0 - det (τ.cls C.A) C.T)),
      τ.sPos C.S (B.v0 - det (τ.cls C.A) C.T) + C.T)) ∨
    (B.v0 = B.c ∧ τ.scf C.S ((B.P 0).1, (B.V 0).2) = B.Z 0) := by
  rcases (B.hPO 0 (Nat.zero_le _)).1.2 with ⟨i, hi, hPi⟩ | ⟨hnR, -, hPs⟩
  · left
    have hv0 : B.v0 = B.c + 1 := by
      unfold v0; rw [if_pos ⟨i, hi⟩]
    refine ⟨hv0, ?_⟩
    have hsv := C.sameSV_inC hi.1 hi.2
    have hat : τ.AtV C.S (τ.ccf C.S (C.S.inC i, (B.V 0).2)) (B.V 0) := (atV_ccf _).congr hsv.symm
    have hψ := (C.rcopy_vals hi.1 hi.2 (B.atL 0 (Nat.zero_le _)) (B.atR 0 (Nat.zero_le _))
      (B.up_succ (Nat.zero_le _))).2
    obtain ⟨j, hj⟩ := C.rGap_of_hIn (AtV.inStrip C.hS (B.inStripD (Nat.zero_le _)) hat)
      (C.ccf_inC_snd _ i)
    have hj' : j = B.c - det (τ.cls C.A) C.T := by
      rw [hj, C.ψ_rGap, B.up 0 (by omega)] at hψ
      push_cast at hψ
      linarith
    rw [C.rGap_eq_ccf] at hj
    obtain ⟨h1, h2⟩ := C.ccf_inC_inj hj
    rw [hPi, h1, h2, hj', hv0, show B.c + 1 - det (τ.cls C.A) C.T =
      B.c - det (τ.cls C.A) C.T + 1 by ring]
  · right
    have hv0 : B.v0 = B.c := by
      unfold v0; rw [if_neg (by rintro ⟨i, hi⟩; exact hnR i hi)]; ring
    refine ⟨hv0, ?_⟩
    rw [← B.P_eq (Nat.zero_le _)]; exact hPs
lemma stop_eq :
    (B.u0 = B.c + B.m ∧ ((B.O B.m).1, (B.V B.m).2) =
      (C.S.outC (sIdx C.n (B.u0 + 1)), τ.sPos C.S (B.u0 + 1))) ∨
    (B.u0 = B.c + B.m + 1 ∧ τ.ccf C.S ((B.O B.m).1, (B.V B.m).2) = B.Z (B.m + 1)) := by
  rcases (B.hPO B.m le_rfl).2.2 with ⟨i, hi, hOi⟩ | ⟨hnL, -, hOc⟩
  · left
    have hu0 : B.u0 = B.c + B.m := by
      unfold u0; rw [if_pos ⟨i, hi⟩]; ring
    refine ⟨hu0, ?_⟩
    have hsv := C.sameSV_outC hi
    have hat : τ.AtV C.S (τ.ccf C.S (C.S.outC i, (B.V B.m).2)) (B.V B.m) :=
      (atV_ccf _).congr hsv.symm
    have hψ := (C.lcopy_vals hi (B.atL B.m le_rfl) (B.atR B.m le_rfl) (B.up_succ le_rfl)).2
    obtain ⟨j, hj⟩ := C.lGap_of_hOut (AtV.inStrip C.hS (B.inStripD le_rfl) hat)
      (C.ccf_outC_snd _ i)
    have hj' : j = B.c + B.m + 1 := by
      rw [hj, C.hψL, B.up (B.m + 1) le_rfl] at hψ
      push_cast at hψ
      linarith
    rw [C.lGap_eq_ccf] at hj
    obtain ⟨h1, h2⟩ := C.ccf_outC_inj hj
    rw [hOi, h1, h2, hj', hu0]
  · right
    have hu0 : B.u0 = B.c + B.m + 1 := by
      unfold u0; rw [if_neg (by rintro ⟨i, hi⟩; exact hnL i hi)]; ring
    refine ⟨hu0, ?_⟩
    rw [← B.O_eq le_rfl]; exact hOc
lemma a0_eq : (B.toCylArc.a0 : ℤ) = B.u0 - B.v0 := by
  classical
  set F := Finset.univ.filter fun k : Fin (B.m + 1) => ∀ i, M.vert (B.P k).1 ≠ C.S.vertex i
    with hF
  set G := Finset.univ.filter fun k : Fin (B.m + 1) => ¬ ∀ i, M.vert (B.P k).1 ≠ C.S.vertex i
    with hG
  have hsum : F.card + G.card = B.m + 1 := by
    rw [hF, hG, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have ha0 : B.toCylArc.a0 = F.card := rfl
  have h0G : (∃ i, B.RC 0 i) → (0 : Fin (B.m + 1)) ∈ G := by
    rintro ⟨i, hi⟩
    simp only [hG, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero, not_forall,
      not_not]
    exact ⟨i, (B.hPO 0 (Nat.zero_le _)).1.1.vert.symm.trans hi.1⟩
  have hmG : (∃ i, (B.V B.m).1 ∈ C.S.sector i) → Fin.last B.m ∈ G := by
    rintro ⟨i, hi⟩
    simp only [hG, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last, not_forall,
      not_not]
    exact ⟨i, (B.hPO B.m le_rfl).1.1.vert.symm.trans (VFCurve.mem_sector_vert hi)⟩
  have hGsub : ∀ k ∈ G, ((k : ℕ) = 0 ∧ ∃ i, B.RC 0 i) ∨
      ((k : ℕ) = B.m ∧ ∃ i, (B.V B.m).1 ∈ C.S.sector i) := by
    intro k hk
    simp only [hG, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hk
    obtain ⟨i, hi⟩ := hk
    have hv : M.vert (B.V k).1 = C.S.vertex i := (B.hPO k k.is_le).1.1.vert.trans hi
    by_cases hs : (B.V k).1 ∈ C.S.sector i
    · have hkm := B.lcopym k k.is_le i hs
      refine Or.inr ⟨hkm, i, ?_⟩
      rw [← hkm]; exact hs
    · have hk0 := B.rcopy0 k k.is_le i hv hs
      refine Or.inl ⟨hk0, i, ?_⟩
      rw [← hk0]; exact ⟨hv, hs⟩
  have hne : B.m ≠ 0 → (0 : Fin (B.m + 1)) ≠ Fin.last B.m := by
    intro hm0 h
    have := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_last] at this
    omega
  rw [ha0]
  unfold v0 u0
  split_ifs with hm h0 h0
  · have h1 := B.one_le_m h0 hm
    have hsub : ({0, Fin.last B.m} : Finset (Fin (B.m + 1))) ⊆ G := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h0G h0
      · exact hmG hm
    have hsub' : G ⊆ ({0, Fin.last B.m} : Finset (Fin (B.m + 1))) := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases hGsub x hx with ⟨hx0, -⟩ | ⟨hxm, -⟩
      · exact Or.inl (Fin.ext (by rw [hx0, Fin.val_zero]))
      · exact Or.inr (Fin.ext (by rw [hxm, Fin.val_last]))
    have h2 : G.card = 2 := by
      rw [Finset.Subset.antisymm hsub' hsub, Finset.card_pair (hne (by omega))]
    omega
  · have hsub' : G ⊆ {Fin.last B.m} := by
      intro x hx
      rw [Finset.mem_singleton]
      rcases hGsub x hx with ⟨-, h0'⟩ | ⟨hxm, -⟩
      · exact absurd h0' h0
      · exact Fin.ext (by rw [hxm, Fin.val_last])
    have h1 : 1 ≤ G.card := Finset.card_pos.2 ⟨_, hmG hm⟩
    have h2 := Finset.card_le_card hsub'
    rw [Finset.card_singleton] at h2
    omega
  · have hsub' : G ⊆ {0} := by
      intro x hx
      rw [Finset.mem_singleton]
      rcases hGsub x hx with ⟨hx0, -⟩ | ⟨-, hm'⟩
      · exact Fin.ext (by rw [hx0, Fin.val_zero])
      · exact absurd hm' hm
    have h1 : 1 ≤ G.card := Finset.card_pos.2 ⟨0, h0G h0⟩
    have h2 := Finset.card_le_card hsub'
    rw [Finset.card_singleton] at h2
    omega
  · have hG0 : G = ∅ := by
      ext x
      simp only [Finset.notMem_empty, iff_false]
      intro hx
      rcases hGsub x hx with ⟨-, h0'⟩ | ⟨-, hm'⟩
      · exact h0 h0'
      · exact hm hm'
    rw [hG0, Finset.card_empty] at hsum
    omega
lemma a0_le : (B.toCylArc.a0 : ℤ) ≤ B.u0 - B.v0 := B.a0_eq.le
lemma pL_eq : M.cornerFace (B.P 0).1 = C.S.face (sIdx C.n (B.c - det (τ.cls C.A) C.T)) := by
  rcases (B.hPO 0 (Nat.zero_le _)).1.2 with ⟨i, hi, -⟩ | ⟨-, hPnc, hPs⟩
  · rcases B.start_eq with ⟨hv0, he⟩ | ⟨hv0, -⟩
    · have h1 : (B.P 0).1 = C.S.inC (sIdx C.n (B.v0 - det (τ.cls C.A) C.T)) :=
        congrArg Prod.fst he
      rw [h1, M.cornerFace_eq, VFCurve.face_α_inC, hv0,
        show B.c + 1 - det (τ.cls C.A) C.T = B.c - det (τ.cls C.A) C.T + 1 by ring, sIdx_succ,
        add_sub_cancel_right]
    · unfold v0 at hv0
      rw [if_pos ⟨i, hi⟩] at hv0
      omega
  · have h : τ.cover.face (M.σ (B.P 0).1, (B.P 0).2) =
        τ.cover.face (τ.cover.α (C.S.inC (sIdx C.n (B.c - det (τ.cls C.A) C.T + 1)),
          τ.sPos C.S (B.c - det (τ.cls C.A) C.T + 1) + C.T)) := by
      have := congrArg Prod.fst (hPs.trans (B.Z0_eq.trans (C.rGap_eq_ccf _)))
      rw [scf_fst, VFCurve.cut_σ_of_ne hPnc] at this
      exact this
    have hf := strip_cover_face_proj h
    simp only [cover_α_apply] at hf
    rw [VFCurve.face_α_inC, sIdx_succ, add_sub_cancel_right] at hf
    exact hf
lemma pR_eq : M.cornerFace (B.O B.m).1 = C.S.face (sIdx C.n (B.c + B.m + 1)) := by
  rcases B.stop_eq with ⟨hu0, he⟩ | ⟨-, he⟩
  · have h1 : (B.O B.m).1 = C.S.outC (sIdx C.n (B.u0 + 1)) := congrArg Prod.fst he
    rw [h1, hu0]
    rfl
  · have h : τ.cover.face (τ.cover.α ((B.O B.m).1, (B.V B.m).2)) =
        τ.cover.face (τ.cover.α (C.S.outC (sIdx C.n (B.c + B.m + 1)),
          τ.sPos C.S (B.c + B.m + 1))) :=
      congrArg Prod.fst (he.trans (B.Zm_eq.trans (C.lGap_eq_ccf _)))
    have hf := strip_cover_face_proj h
    simp only [cover_α_apply] at hf
    rw [VFCurve.face_α_outC] at hf
    rw [M.cornerFace_eq]
    exact hf
lemma P_nc {k : ℕ} (hk : k ≤ B.m) (hk1 : 1 ≤ k) :
    ∀ i, (B.P k).1 ≠ C.S.inC i ∧ (B.P k).1 ≠ C.S.outC i := by
  rcases (B.hPO k hk).1.2 with ⟨i, hi, -⟩ | ⟨-, hPnc, -⟩
  · have := B.rcopy0 k hk i hi.1 hi.2
    omega
  · exact hPnc
lemma P0_nc (hv : B.v0 = B.c) : ∀ i, (B.P 0).1 ≠ C.S.inC i ∧ (B.P 0).1 ≠ C.S.outC i := by
  rcases (B.hPO 0 (Nat.zero_le _)).1.2 with ⟨i, hi, -⟩ | ⟨-, hPnc, -⟩
  · unfold v0 at hv
    rw [if_pos ⟨i, hi⟩] at hv
    omega
  · exact hPnc
lemma O_nc {k : ℕ} (hk : k < B.m) : ∀ i, (B.O k).1 ≠ C.S.inC i ∧ (B.O k).1 ≠ C.S.outC i := by
  rcases (B.hPO k hk.le).2.2 with ⟨i, hi, -⟩ | ⟨-, hOnc, -⟩
  · have := B.lcopym k hk.le i hi
    omega
  · exact hOnc
lemma Om_nc (hu : B.u0 = B.c + B.m + 1) :
    ∀ i, (B.O B.m).1 ≠ C.S.inC i ∧ (B.O B.m).1 ≠ C.S.outC i := by
  rcases (B.hPO B.m le_rfl).2.2 with ⟨i, hi, -⟩ | ⟨-, hOnc, -⟩
  · unfold u0 at hu
    rw [if_pos ⟨i, hi⟩] at hu
    omega
  · exact hOnc
public noncomputable def toBlueArc {u v : ℤ} (hv : v ≤ B.c) (hu : B.c + B.m + 1 ≤ u) :
    BlueArc C.A C.ψ C.T C.S u v where
  CA := B.toCylArc
  Z := B.Z
  V := B.V
  c := B.c
  v0 := B.v0
  u0 := B.u0
  apos := cylArc_apos B.hPO
  bL := rfl
  bR := rfl
  v_le_c := hv
  c_le_v0 := B.c_le_v0
  v0_le_u0 := B.v0_le_u0
  u0_le := B.u0_le
  le_u := hu
  a0_eq := B.a0_eq
  inStrip := B.inStrip
  ψZ := B.up
  Z0 := B.Z0_eq
  Zm := B.Zm_eq
  atL := B.atL
  atR := B.atR
  inC_sv k := (B.P_eq k.is_le).symm ▸ (B.hPO k k.is_le).1.1
  outC_sv k := (B.O_eq k.is_le).symm ▸ (B.hPO k k.is_le).2.1
  inC_scf k hk := B.P_scf k.is_le hk
  outC_ccf k hk := B.O_ccf hk
  start := by
    show (B.v0 = B.c + 1 ∧ ((B.P ((0 : Fin (B.m + 1)) : ℕ)).1, (B.V ((0 : Fin (B.m + 1)) : ℕ)).2) =
      _) ∨ (B.v0 = B.c ∧ τ.scf C.S ((B.P ((0 : Fin (B.m + 1)) : ℕ)).1,
        (B.V ((0 : Fin (B.m + 1)) : ℕ)).2) = B.Z ((0 : Fin (B.m + 1)) : ℕ))
    rw [Fin.val_zero]
    exact B.start_eq
  stop := by
    show (B.u0 = B.c + B.m ∧ ((B.O ((Fin.last B.m) : ℕ)).1, (B.V B.m).2) = _) ∨
      (B.u0 = B.c + B.m + 1 ∧ τ.ccf C.S ((B.O ((Fin.last B.m) : ℕ)).1, (B.V B.m).2) =
        B.Z (B.m + 1))
    rw [Fin.val_last]
    exact B.stop_eq
  pL := by
    show M.cornerFace (B.P ((0 : Fin (B.m + 1)) : ℕ)).1 = _
    rw [Fin.val_zero]
    exact B.pL_eq
  pR := by
    show M.cornerFace (B.O ((Fin.last B.m) : ℕ)).1 = _
    rw [Fin.val_last]
    exact B.pR_eq
  inC_nc k hk := B.P_nc k.is_le hk
  outC_nc k hk := B.O_nc hk
  start_nc h := by
    show ∀ i, (B.P ((0 : Fin (B.m + 1)) : ℕ)).1 ≠ C.S.inC i ∧
      (B.P ((0 : Fin (B.m + 1)) : ℕ)).1 ≠ C.S.outC i
    rw [Fin.val_zero]
    exact B.P0_nc h
  stop_nc h := by
    show ∀ i, (B.O ((Fin.last B.m) : ℕ)).1 ≠ C.S.inC i ∧
      (B.O ((Fin.last B.m) : ℕ)).1 ≠ C.S.outC i
    rw [Fin.val_last]
    exact B.Om_nc h
end BStrip
theorem nonempty_blueArc {u v : ℤ} (huv : v < u) (hlen : u - v ≤ C.n)
    (p : (τ.stripGraph C.S).Walk (τ.lGap C.S u) (τ.rGap C.S C.T (v - det (τ.cls C.A) C.T)))
    (hp : (p.length : ℤ) ≤ u - v) : Nonempty (BlueArc C.A C.ψ C.T C.S u v) := by
  obtain ⟨B, hv, hu⟩ := C.exists_bStrip hlen (C.cand_of_walk huv p hp)
  exact ⟨B.toBlueArc hv hu⟩
end BlueCtx
lemma inStrip_rGap_all {τ : M.TorusCoords} {n : ℕ} {S : M.VFCurve n} (hS : S.IsSimple)
    {T : ℤ × ℤ} {k0 : ℤ} (h0 : τ.InStrip S (τ.rGap S T k0)) (k : ℤ) :
    τ.InStrip S (τ.rGap S T k) := by
  have key : ∀ d : ℤ, τ.InStrip S (τ.rGap S T (k0 + d)) := by
    intro d
    induction d using Int.induction_on with
    | zero => simpa using h0
    | succ i ih =>
      rw [← add_assoc]
      exact SimpleGraph.Reachable.trans ih (rGap_reach_succ hS T _)
    | pred i ih =>
      have h := rGap_reach_succ (τ := τ) hS T (k0 + (-(i : ℤ) - 1))
      rw [show k0 + (-(i : ℤ) - 1) + 1 = k0 + -(i : ℤ) by ring] at h
      exact SimpleGraph.Reachable.trans ih h.symm
  simpa using key (k - k0)
theorem exists_blueArc {τ : M.TorusCoords} (hτ : τ.IsGood) (hZ : τ.ZeroClassBd)
    {A B : Finset D} (hA : M.IsFamily A) (hB : M.Balanced B)
    (hAB : det (τ.cls A) (τ.cls B) ≠ 0)
    {n : ℕ} (S : M.VFCurve n) (hS : S.IsSimple)
    (hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    {T : ℤ × ℤ} (hT : det T (τ.curveCls S) = 1)
    {ψ : τ.cover.Face → ℤ} (hψ : τ.IsHeight A ψ) (hψL : ∀ k, ψ (τ.lGap S k).1 = k)
    {u v : ℤ} (huv : v < u) (hlen : u - v < n + 1)
    (p : (τ.stripGraph S).Walk (τ.lGap S u) (τ.rGap S T (v - det (τ.cls A) T)))
    (hp : (p.length : ℤ) ≤ u - v) :
    Nonempty (BlueArc A ψ T S u v) := by
  have hR : ∀ k, τ.InStrip S (τ.rGap S T k) :=
    inStrip_rGap_all hS (SimpleGraph.Reachable.trans (inStrip_lGap hS u) p.reachable)
  let C : BlueCtx τ := ⟨hτ, hZ, n, S, hS, A, hA, hSA, B, hB, hAB, T, hT, hR, ψ, hψ, hψL⟩
  exact C.nonempty_blueArc huv (show u - v ≤ (n : ℤ) by omega) p hp
namespace FiveData
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ρ : G.RotationSystem} {τ : ρ.toCMap.TorusCoords} (F : FiveData ρ τ)
lemma det_A_B_ne : det (τ.cls F.A) (τ.cls F.B) ≠ 0 := by
  have hB : τ.cls F.B = τ.cls F.A - τ.curveCls F.S := by rw [← F.hd, sub_sub_cancel]
  rw [hB, det_sub_right, det_self, ← F.hSA]
  push_cast
  omega
theorem exists_blueArc {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0) (hS0 : S0.IsSimple)
    (hS0N : ((n0 + 1 : ℕ) : ℤ) = det (τ.cls F.A) (τ.curveCls F.S))
    (hS0Γ : τ.curveCls S0 = τ.curveCls F.S)
    {ψ : τ.cover.Face → ℤ} (hψ : τ.IsHeight F.A ψ) (hψL : ∀ k, ψ (τ.lGap S0 k).1 = k)
    {u v : ℤ} (huv : v < u) (hlen : u - v < n0 + 1)
    (p : (τ.stripGraph S0).Walk (τ.lGap S0 u) (τ.rGap S0 F.T (v - det (τ.cls F.A) F.T)))
    (hp : (p.length : ℤ) ≤ u - v) :
    Nonempty (BlueArc F.A ψ F.T S0 u v) :=
  TorusCoords.exists_blueArc F.hτ F.hZ F.hA F.hB.balanced F.det_A_B_ne S0 hS0
    (by rw [hS0Γ]; exact hS0N) (by rw [hS0Γ]; exact F.hTΓ) hψ hψL huv hlen p hp
end FiveData
end GNW.CMap.TorusCoords
end

-- === MOD 223: GNW.TorusFiveBlueArcAlign ===
section
open Equiv Function Fin.NatCast
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
lemma bal_mod {N e i : ℕ} (he : e ≤ N) (hi : i < N) :
    (e + (i + N - e) % N) % N = i ∧ (e + (i + N - e) % N + 1) % N = (i + 1) % N := by
  constructor
  · rw [Nat.add_mod_mod, show e + (i + N - e) = i + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hi]
  · rw [show e + (i + N - e) % N + 1 = (e + 1) + (i + N - e) % N by ring, Nat.add_mod_mod,
      show e + 1 + (i + N - e) = (i + 1) + N by omega, Nat.add_mod_right]
lemma bal_natCast_ne_zero {n t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ n) : (t : Fin (n + 1)) ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega), Fin.val_zero] at this
  omega
variable {n : ℕ} {S : M.VFCurve n}
lemma bal_sface_snd {x : D} {z z' : ℤ × ℤ} (h : τ.sface S (x, z) = τ.sface S (x, z')) : z = z' :=
  congrArg Prod.snd (sr_eq_of_cover_face_eq (congrArg Prod.fst h) rfl)
lemma bal_lGap_eq (hS : S.IsSimple) (k : ℤ) :
    τ.lGap S k = τ.sface S (M.σ (S.inC (sIdx n (k + 1))), τ.sPos S (k + 1)) := by
  refine Prod.ext (lGap_fst_eq k) ?_
  rw [lGap_snd hS]
  show S.cut.cornerFace (S.outC 0) = S.cut.face (M.σ (S.inC (sIdx n (k + 1))))
  rw [← VFCurve.cut_cornerFace_outC_eq_face hS]
  exact VFCurve.cut_cornerFace_outC hS _ _
lemma bal_rGap_eq_ccf (hS : S.IsSimple) (T : ℤ × ℤ) (k : ℤ) : τ.rGap S T k =
    τ.ccf S (S.inC (sIdx n (k + 1)), τ.sPos S (k + 1) + T) := by
  refine Prod.ext ?_ ?_
  · rw [rGap_fst, lGap_fst_eq]
    show τ.cover.face (shift T (M.σ (S.inC (sIdx n (k + 1))), τ.sPos S (k + 1))) =
      τ.cover.face (τ.cover.α (S.inC (sIdx n (k + 1)), τ.sPos S (k + 1) + T))
    rw [τ.cover.face_α_eq_face_σ]
    rfl
  · rw [rGap_snd hS]
    exact (VFCurve.cut_cornerFace_inC hS 0 _).trans (S.cut.cornerFace_eq _)
lemma bal_ccf_inC_inj (hS : S.IsSimple) {i i' : Fin (n + 1)} {z z' : ℤ × ℤ}
    (h : τ.ccf S (S.inC i, z) = τ.ccf S (S.inC i', z')) : i = i' ∧ z = z' := by
  have h1 : τ.cover.face (τ.cover.α (S.inC i, z)) = τ.cover.face (τ.cover.α (S.inC i', z')) :=
    congrArg Prod.fst h
  have hf := strip_cover_face_proj h1
  simp only [cover_α_apply] at hf
  rw [VFCurve.face_α_inC, VFCurve.face_α_inC] at hf
  have hii : i = i' := by
    have := hS.2 hf
    simpa using this
  subst hii
  have h2 := congrArg τ.cover.α (sr_eq_of_cover_face_eq h1 rfl)
  rw [τ.cover.α_α, τ.cover.α_α] at h2
  exact ⟨rfl, congrArg Prod.snd h2⟩
lemma bal_lGap_inv (hS : S.IsSimple) {x : Fin (n + 1)} {z : ℤ × ℤ} {k : ℤ}
    (h : τ.lGap S k = τ.sface S (M.σ (S.inC x), z)) :
    x = sIdx n (k + 1) ∧ z = τ.sPos S (k + 1) := by
  rw [bal_lGap_eq hS] at h
  have h1 : τ.cover.face (M.σ (S.inC (sIdx n (k + 1))), τ.sPos S (k + 1)) =
      τ.cover.face (M.σ (S.inC x), z) := congrArg Prod.fst h
  have hf : M.cornerFace (S.inC (sIdx n (k + 1))) = M.cornerFace (S.inC x) :=
    strip_cover_face_proj h1
  rw [M.cornerFace_eq, M.cornerFace_eq, VFCurve.face_α_inC, VFCurve.face_α_inC] at hf
  have hx : sIdx n (k + 1) = x := by
    have := hS.2 hf
    simpa using this
  subst hx
  exact ⟨rfl, (bal_sface_snd h).symm⟩
namespace BlueArc
variable {A : Finset D} {ψ : τ.cover.Face → ℤ} {T : ℤ × ℤ} {u v : ℤ} (BA : BlueArc A ψ T S u v)
lemma oL_eq (hS : S.IsSimple) : BA.CA.oL = false :=
  BA.CA.oL_eq_of_bL hS (o := false) BA.bL
lemma eS_eq : (BA.CA.eS : ℤ) = BA.v0 - BA.c := by
  rcases BA.start with ⟨hv, he⟩ | ⟨hv, -⟩
  · have h1 : BA.CA.arc.inC 0 = S.inC (sIdx n (BA.v0 - det (τ.cls A) T)) := congrArg Prod.fst he
    rw [BA.CA.eS_eq_one_of ⟨_, Or.inl h1⟩, hv]
    push_cast; ring
  · have h0 : BA.CA.eS = 0 := by
      unfold CylArc.eS
      rw [if_neg]
      rintro ⟨i, hi | hi⟩
      · exact (BA.start_nc hv i).1 hi
      · exact (BA.start_nc hv i).2 hi
    rw [h0, hv]; simp
lemma eE_eq : (BA.CA.eE : ℤ) = BA.c + BA.CA.m + 1 - BA.u0 := by
  rcases BA.stop with ⟨hu, he⟩ | ⟨hu, -⟩
  · have h1 : BA.CA.arc.outC (Fin.last BA.CA.m) = S.outC (sIdx n (BA.u0 + 1)) :=
      congrArg Prod.fst he
    rw [BA.CA.eE_eq_one_of ⟨_, Or.inr h1⟩, hu]
    push_cast; ring
  · have h0 : BA.CA.eE = 0 := by
      unfold CylArc.eE
      rw [if_neg]
      rintro ⟨i, hi | hi⟩
      · exact (BA.stop_nc hu i).1 hi
      · exact (BA.stop_nc hu i).2 hi
    rw [h0, hu]; ring
lemma pR_eq' (hS : S.IsSimple) : BA.CA.pR = sIdx n (BA.c + BA.CA.m + 1) :=
  (hS.2 ((BA.CA.cornerFace_outC_last hS).symm.trans BA.pR))
lemma pL_eq' (hS : S.IsSimple) : BA.CA.pL = sIdx n (BA.c - det (τ.cls A) T) :=
  (hS.2 ((BA.CA.cornerFace_inC_zero hS).symm.trans BA.pL))
lemma outC_ne_arc (hS : S.IsSimple) {x : Fin (n + 1)}
    (hx : BA.u0 = BA.c + BA.CA.m → x ≠ sIdx n (BA.c + BA.CA.m + 1)) :
    ∀ k, S.outC x ≠ BA.CA.arc.inC k ∧ S.outC x ≠ BA.CA.arc.outC k := by
  intro k
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos (k : ℕ) with hk | hk
    · have hk0 : k = 0 := Fin.ext hk
      subst hk0
      rcases BA.start with ⟨-, he⟩ | ⟨hv, -⟩
      · have h1 : BA.CA.arc.inC 0 = S.inC (sIdx n (BA.v0 - det (τ.cls A) T)) :=
          congrArg Prod.fst he
        exact VFCurve.inC_ne_outC hS _ _ (h1.symm.trans h.symm)
      · exact (BA.start_nc hv x).2 h.symm
    · exact (BA.inC_nc k hk x).2 h.symm
  · intro h
    rcases Nat.lt_or_ge (k : ℕ) BA.CA.m with hk | hk
    · exact (BA.outC_nc k hk x).2 h.symm
    · have hk' : k = Fin.last BA.CA.m := Fin.ext (by have := k.isLt; simp; omega)
      subst hk'
      rcases BA.stop with ⟨hu, he⟩ | ⟨hu, -⟩
      · have h1 : BA.CA.arc.outC (Fin.last BA.CA.m) = S.outC (sIdx n (BA.u0 + 1)) :=
          congrArg Prod.fst he
        apply hx hu
        have := VFCurve.outC_injective hS (h.trans h1)
        rw [this, hu]
      · exact (BA.stop_nc hu x).2 h.symm
lemma inC_ne_arc (hS : S.IsSimple) {y : Fin (n + 1)}
    (hy : BA.v0 = BA.c + 1 → y ≠ sIdx n (BA.v0 - det (τ.cls A) T)) :
    ∀ k, S.inC y ≠ BA.CA.arc.inC k ∧ S.inC y ≠ BA.CA.arc.outC k := by
  intro k
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos (k : ℕ) with hk | hk
    · have hk0 : k = 0 := Fin.ext hk
      subst hk0
      rcases BA.start with ⟨hv, he⟩ | ⟨hv, -⟩
      · have h1 : BA.CA.arc.inC 0 = S.inC (sIdx n (BA.v0 - det (τ.cls A) T)) :=
          congrArg Prod.fst he
        exact hy hv (VFCurve.inC_injective hS (h.trans h1))
      · exact (BA.start_nc hv y).1 h.symm
    · exact (BA.inC_nc k hk y).1 h.symm
  · intro h
    rcases Nat.lt_or_ge (k : ℕ) BA.CA.m with hk | hk
    · exact (BA.outC_nc k hk y).1 h.symm
    · have hk' : k = Fin.last BA.CA.m := Fin.ext (by have := k.isLt; simp; omega)
      subst hk'
      rcases BA.stop with ⟨-, he⟩ | ⟨hu, -⟩
      · have h1 : BA.CA.arc.outC (Fin.last BA.CA.m) = S.outC (sIdx n (BA.u0 + 1)) :=
          congrArg Prod.fst he
        exact VFCurve.inC_ne_outC hS _ _ (h.trans h1)
      · exact (BA.stop_nc hu y).1 h.symm
lemma eS_le_N : BA.CA.eS ≤ BA.CA.N := by
  have := BA.CA.eS_le; have := BA.CA.two_le_N; omega
lemma pt_σ (L : BA.CA.DPos τ) (x : D) :
    L.pt (BA.CA.disc.σ x) = (BA.CA.disc.σ x, (L.pt x).2) :=
  Prod.ext rfl (L.pt_of_vert (BA.CA.disc.vert_σ x))
variable (CD : CylDisc BA.CA)
include CD
public noncomputable def tix (s : ℕ) : Fin (CD.m' + 1) :=
  ⟨(s + BA.CA.N - BA.CA.eS) % BA.CA.N, by
    rw [CD.hN]; exact Nat.mod_lt _ (by have := BA.CA.two_le_N; omega)⟩
lemma tix_val (s : ℕ) : (BA.tix CD s : ℕ) = (s + BA.CA.N - BA.CA.eS) % BA.CA.N := rfl
lemma c_tix (hS : S.IsSimple) {s : ℕ} (hs : s < BA.CA.N) : CD.c (-BA.tix CD s) = BA.CA.w s := by
  rw [CD.c_eq]
  show BA.CA.w ((BA.CA.r0 + (BA.tix CD s : ℕ)) % BA.CA.N) = _
  rw [BA.tix_val, BA.CA.r0_false (BA.oL_eq hS), (bal_mod (BA.eS_le_N) hs).1]
lemma c_tix_succ (hS : S.IsSimple) {s : ℕ} (hs : s < BA.CA.N) :
    CD.c (-(BA.tix CD s + 1)) = BA.CA.w ((s + 1) % BA.CA.N) := by
  rw [CD.c_eq]
  have hv : ((BA.tix CD s + 1 : Fin (CD.m' + 1)) : ℕ) =
      ((s + BA.CA.N - BA.CA.eS) % BA.CA.N + 1) % BA.CA.N := by
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, BA.tix_val, CD.hN]
  show BA.CA.w ((BA.CA.r0 + ((BA.tix CD s + 1 : Fin (CD.m' + 1)) : ℕ)) % BA.CA.N) = _
  rw [hv, BA.CA.r0_false (BA.oL_eq hS), Nat.add_mod_mod, ← add_assoc,
    (bal_mod (BA.eS_le_N) hs).2]
lemma gap_rel (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere) (L : BA.CA.DPos τ)
    {s : ℕ} (hs : s < BA.CA.N) :
    τ.sface S (τ.cover.α (L.pt (BA.CA.w s))) =
      τ.sface S (L.pt (BA.CA.disc.σ (BA.CA.w ((s + 1) % BA.CA.N)))) := by
  have h := CD.faceLift_gap' L hS hMs hZ (BA.tix CD s)
  have h2 := CD.faceLift_gap L hS hMs hZ (BA.tix CD s)
  rw [h, ← neg_add', BA.c_tix CD hS hs, BA.c_tix_succ CD hS hs] at h2
  exact h2
lemma gap_lift (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere) (L : BA.CA.DPos τ)
    {s : ℕ} (hs : s < BA.CA.N) :
    CD.faceLift L hS ((CD.K hMs hZ).gap (BA.tix CD s)) =
      τ.sface S (τ.cover.α (L.pt (BA.CA.w s))) := by
  rw [CD.faceLift_gap' L hS hMs hZ, BA.c_tix CD hS hs]
lemma arc_chain (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere) (L : BA.CA.DPos τ)
    (h0 : L.pt (BA.CA.arc.outC 0) = (BA.CA.arc.outC 0, (BA.V 0).2)) :
    ∀ k : Fin (BA.CA.m + 1), L.pt (BA.CA.arc.outC k) = (BA.CA.arc.outC k, (BA.V k).2) := by
  have hN := BA.CA.arith
  intro k
  induction k using Fin.induction with
  | zero => simpa using h0
  | succ i ih =>
    have hi := i.isLt
    have hs : (i : ℕ) < BA.CA.N := by omega
    have hrel := BA.gap_rel CD hS hMs hZ L hs
    rw [Nat.mod_eq_of_lt (by omega), BA.CA.w_outC_fin (k := i.castSucc) (by simp),
      BA.CA.w_outC_fin (k := i.succ) (by simp), ih, BA.pt_σ,
      VFArc.cut_σ_outC BA.CA.simple] at hrel
    have e1 : τ.sface S (τ.cover.α (BA.CA.arc.outC i.castSucc, (BA.V (i.castSucc : ℕ)).2)) =
        BA.Z ((i : ℕ) + 1) := by
      have := BA.outC_ccf i.castSucc (by rw [Fin.coe_castSucc]; exact hi)
      rw [Fin.coe_castSucc] at this
      exact this
    have e2 : τ.sface S (S.cut.σ (BA.CA.arc.inC i.succ), (BA.V (i.succ : ℕ)).2) =
        BA.Z ((i : ℕ) + 1) := by
      have := BA.inC_scf i.succ (by simp)
      rw [Fin.val_succ] at this
      rw [Fin.val_succ]
      exact this
    have hz := bal_sface_snd ((e2.trans e1.symm).trans hrel)
    exact Prod.ext rfl hz.symm
lemma p_chain (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere) (L : BA.CA.DPos τ)
    (hL : ∀ k : Fin (BA.CA.m + 1), L.pt (BA.CA.arc.outC k) = (BA.CA.arc.outC k, (BA.V k).2)) :
    ∀ d : ℕ, d ≤ BA.CA.lenR → τ.sface S (τ.cover.α (L.pt (BA.CA.w (BA.CA.m + d)))) =
      τ.lGap S (BA.c + BA.CA.m + d + 1) := by
  obtain ⟨hN, hLS, hRE, heS1, heE1, hKkA⟩ := BA.CA.arith
  have hoL := BA.oL_eq hS
  intro d
  induction d with
  | zero =>
    intro _
    rw [Nat.add_zero, BA.CA.w_outC_fin (k := Fin.last BA.CA.m) (by simp), hL, Fin.val_last]
    rcases BA.stop with ⟨hu, he⟩ | ⟨-, he⟩
    · rw [he]
      show τ.lGap S (BA.u0 + 1) = _
      rw [hu]; push_cast; ring_nf
    · rw [show τ.sface S (τ.cover.α (BA.CA.arc.outC (Fin.last BA.CA.m), (BA.V BA.CA.m).2)) =
        τ.ccf S (BA.CA.arc.outC (Fin.last BA.CA.m), (BA.V BA.CA.m).2) from rfl, he, BA.Zm]
      push_cast; ring_nf
  | succ d ih =>
    intro hd
    have ih' := ih (by omega)
    have hs : BA.CA.m + d < BA.CA.N := by omega
    have hrel := BA.gap_rel CD hS hMs hZ L hs
    rw [ih', Nat.mod_eq_of_lt (by omega)] at hrel
    set t := BA.CA.m + BA.CA.lenR - (BA.CA.m + d + 1) + BA.CA.eE with ht
    have hw : BA.CA.w (BA.CA.m + d + 1) = S.outC (BA.CA.pR - (t : Fin (n + 1))) := by
      rw [BA.CA.w_holeR (by omega) (by omega) ht.symm, hoL]
      rfl
    have hnc := BA.outC_ne_arc hS (x := BA.CA.pR - (t : Fin (n + 1))) (by
      intro hu hx
      have heE : BA.CA.eE = 1 := by have := BA.eE_eq; rw [hu] at this; omega
      rw [BA.pR_eq' hS] at hx
      have h0 : ((t : ℕ) : Fin (n + 1)) = 0 := sub_eq_self.1 hx
      exact bal_natCast_ne_zero (n := n) (t := t) (by omega) (by omega) h0)
    have hσ : BA.CA.disc.σ (S.outC (BA.CA.pR - (t : Fin (n + 1)))) =
        M.σ (S.inC (BA.CA.pR - (t : Fin (n + 1)))) := by
      rw [show BA.CA.disc.σ (S.outC (BA.CA.pR - (t : Fin (n + 1)))) =
        S.cut.σ (S.outC (BA.CA.pR - (t : Fin (n + 1)))) from
        VFArc.cut_σ_of_ne (A := BA.CA.arc) hnc, VFCurve.cut_σ_outC hS]
    rw [hw, BA.pt_σ, hσ] at hrel
    obtain ⟨hx, hz⟩ := bal_lGap_inv hS hrel
    rw [show BA.CA.m + (d + 1) = BA.CA.m + d + 1 by omega, hw]
    show τ.sface S (τ.cover.α (S.outC (BA.CA.pR - (t : Fin (n + 1))),
      (L.pt (S.outC (BA.CA.pR - (t : Fin (n + 1))))).2)) = _
    rw [hz, hx, show BA.c + ↑BA.CA.m + ↑(d + 1) + 1 = BA.c + ↑BA.CA.m + ↑d + 1 + 1 by
      push_cast; ring]
    rfl
lemma q_chain (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere) (L : BA.CA.DPos τ)
    (hL : ∀ k : Fin (BA.CA.m + 1), L.pt (BA.CA.arc.outC k) = (BA.CA.arc.outC k, (BA.V k).2)) :
    ∀ j : ℕ, j ≤ n → τ.sface S (τ.cover.α (L.pt (BA.CA.w (BA.CA.N - 1 - j)))) =
      τ.rGap S T (BA.v0 + j - det (τ.cls A) T) := by
  obtain ⟨hN, hLS, hRE, heS1, heE1, hKkA⟩ := BA.CA.arith
  have hoL := BA.oL_eq hS
  have heS := BA.eS_eq
  intro j
  induction j with
  | zero =>
    intro _
    have hs : BA.CA.N - 1 - 0 < BA.CA.N := by omega
    rw [BA.gap_rel CD hS hMs hZ L hs, show (BA.CA.N - 1 - 0 + 1) % BA.CA.N = 0 by
      rw [show BA.CA.N - 1 - 0 + 1 = BA.CA.N by omega, Nat.mod_self],
      BA.CA.w_outC_fin (k := 0) (by simp), BA.pt_σ, VFArc.cut_σ_outC BA.CA.simple, hL 0,
      Fin.val_zero]
    show τ.scf S (BA.CA.arc.inC 0, (BA.V 0).2) = _
    rcases BA.start with ⟨hv, he⟩ | ⟨hv, he⟩
    · rw [he]
      show τ.sface S (S.cut.σ (S.inC _), _) = _
      rw [VFCurve.cut_σ_inC hS, show BA.v0 + ((0 : ℕ) : ℤ) - det (τ.cls A) T =
        BA.v0 - det (τ.cls A) T by push_cast; ring]
      rfl
    · rw [he, BA.Z0, hv, show BA.c + ((0 : ℕ) : ℤ) - det (τ.cls A) T =
        BA.c - det (τ.cls A) T by push_cast; ring]
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    have hs : BA.CA.N - 1 - (j + 1) < BA.CA.N := by omega
    have hrel := BA.gap_rel CD hS hMs hZ L hs
    rw [show (BA.CA.N - 1 - (j + 1) + 1) % BA.CA.N = BA.CA.N - 1 - j by
      rw [Nat.mod_eq_of_lt (by omega)]; omega] at hrel
    set t := BA.CA.N - 1 - (BA.CA.N - 1 - j) + BA.CA.eS with ht
    have hw : BA.CA.w (BA.CA.N - 1 - j) = S.inC (BA.CA.pL + 1 + (t : Fin (n + 1))) := by
      rw [BA.CA.w_holeL (by omega) ht.symm, hoL]
      rfl
    have hnc := BA.inC_ne_arc hS (y := BA.CA.pL + 1 + (t : Fin (n + 1))) (by
      intro hv hy
      have heS1' : BA.CA.eS = 1 := by rw [hv] at heS; omega
      rw [BA.pL_eq' hS, hv, show BA.c + 1 - det (τ.cls A) T = BA.c - det (τ.cls A) T + 1 by ring,
        sIdx_succ] at hy
      have h0 : ((t : ℕ) : Fin (n + 1)) = 0 :=
        add_left_cancel (a := sIdx n (BA.c - det (τ.cls A) T) + 1) (by rw [add_zero]; exact hy)
      exact bal_natCast_ne_zero (n := n) (t := t) (by omega) (by omega) h0)
    have hσ : BA.CA.disc.σ (S.inC (BA.CA.pL + 1 + (t : Fin (n + 1)))) =
        M.σ (S.outC (BA.CA.pL + 1 + (t : Fin (n + 1)))) := by
      rw [show BA.CA.disc.σ (S.inC (BA.CA.pL + 1 + (t : Fin (n + 1)))) =
        S.cut.σ (S.inC (BA.CA.pL + 1 + (t : Fin (n + 1)))) from
        VFArc.cut_σ_of_ne (A := BA.CA.arc) hnc, VFCurve.cut_σ_inC hS]
    rw [hw, BA.pt_σ, hσ] at hrel
    rw [hw] at ih'
    have ih'' : τ.ccf S (S.inC (BA.CA.pL + 1 + (t : Fin (n + 1))),
        (L.pt (S.inC (BA.CA.pL + 1 + (t : Fin (n + 1))))).2) =
        τ.ccf S (S.inC (sIdx n (BA.v0 + j - det (τ.cls A) T + 1)),
          τ.sPos S (BA.v0 + j - det (τ.cls A) T + 1) + T) := by
      rw [← bal_rGap_eq_ccf hS]; exact ih'
    obtain ⟨hy, hz⟩ := bal_ccf_inC_inj hS ih''
    rw [hrel, hz, hy, show BA.v0 + ((j + 1 : ℕ) : ℤ) - det (τ.cls A) T =
      BA.v0 + j - det (τ.cls A) T + 1 by push_cast; ring]
    rfl
theorem Kk_eq (hS : S.IsSimple) : (CD.Kk : ℤ) = n + 1 + (BA.u0 - BA.v0) := by
  rw [CD.Kk_eq hS]
  push_cast
  rw [BA.a0_eq]
theorem align (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere) :
    ∃ L : BA.CA.DPos τ,
      (∀ (i : ℕ) (hi : i - 1 < (CD.K hMs hZ).n), CD.Kk < n + 1 + i → i ≤ n + 1 →
        CD.faceLift L hS ((CD.K hMs hZ).gap ⟨i - 1, hi⟩) = τ.lGap S (BA.v0 + i)) ∧
      (∀ (j : ℕ) (hj : 2 * CD.Kk + CD.e1 - 1 - j < (CD.K hMs hZ).n), j < n + 1 →
        CD.faceLift L hS ((CD.K hMs hZ).gap ⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩) =
          τ.rGap S T (BA.v0 + j - det (τ.cls A) T)) := by
  obtain ⟨hN, hLS, hRE, heS1, heE1, hKkA⟩ := BA.CA.arith
  have hNeq := BA.CA.N_eq
  have hm1 := CylDisc.fo_eS_eE hS BA.CA
  have hKk := CD.hKk
  have he1 := CD.he1eq
  have hNm := CD.hN
  have heS := BA.eS_eq
  obtain ⟨L0⟩ := BA.CA.exists_dPos CD hZ τ
  set L := L0.shift ((BA.V 0).2 - L0.P (BA.CA.disc.vert (BA.CA.arc.outC 0))) with hLdef
  have h0 : L.pt (BA.CA.arc.outC 0) = (BA.CA.arc.outC 0, (BA.V 0).2) := by
    rw [hLdef, CylArc.DPos.shift_pt]
    congr 1
    abel
  have hL := BA.arc_chain CD hS hMs hZ L h0
  refine ⟨L, fun i hi hlo hhi => ?_, fun j hj hjN => ?_⟩
  · have hiK : i - 1 < CD.m' + 1 := hi
    have hi1 : 1 ≤ i := by omega
    have hidx : (⟨i - 1, hi⟩ : Fin ((CD.K hMs hZ).n)) = BA.tix CD (BA.CA.m + (BA.CA.eS + i - 1 - BA.CA.m)) := by
      apply Fin.ext
      show i - 1 = (BA.tix CD _ : ℕ)
      rw [BA.tix_val, show BA.CA.m + (BA.CA.eS + i - 1 - BA.CA.m) + BA.CA.N - BA.CA.eS =
        (i - 1) + BA.CA.N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hidx, BA.gap_lift CD hS hMs hZ L (by omega),
      BA.p_chain CD hS hMs hZ L hL _ (by omega)]
    congr 1
    have : ((BA.CA.eS + i - 1 - BA.CA.m : ℕ) : ℤ) = BA.CA.eS + i - 1 - BA.CA.m := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [this]
    linarith
  · have hidx : (⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩ : Fin ((CD.K hMs hZ).n)) =
        BA.tix CD (BA.CA.N - 1 - j) := by
      apply Fin.ext
      show 2 * CD.Kk + CD.e1 - 1 - j = (BA.tix CD _ : ℕ)
      rw [BA.tix_val, show BA.CA.N - 1 - j + BA.CA.N - BA.CA.eS =
        (BA.CA.N - 1 - j - BA.CA.eS) + BA.CA.N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hidx, BA.gap_lift CD hS hMs hZ L (by omega), BA.q_chain CD hS hMs hZ L hL j (by omega)]
theorem hdist (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere) {s e : ℕ}
    (hs0 : CD.Kk < n + 1 + s) (heN : e ≤ n + 1)
    (hred : ∀ i j : ℕ, s ≤ i → i ≤ j → j < e →
      ∀ p : (τ.stripGraph S).Walk (τ.lGap S (BA.v0 + i)) (τ.rGap S T (BA.v0 + j - det (τ.cls A) T)),
        (j : ℤ) - i + 2 ≤ p.length) :
    ∀ (i j : ℕ) (hi : i - 1 < (CD.K hMs hZ).n)
      (hj : 2 * CD.Kk + CD.e1 - 1 - j < (CD.K hMs hZ).n), s ≤ i → i ≤ j → j < e →
      (j : ℤ) - i + 2 ≤ (CD.K hMs hZ).faceDist ((CD.K hMs hZ).gap ⟨i - 1, hi⟩)
        ((CD.K hMs hZ).gap ⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩) := by
  obtain ⟨L, hp, hq⟩ := BA.align CD hS hMs hZ
  intro i j hi hj hsi hij hje
  obtain ⟨w, hw⟩ := CD.exists_strip_walk_faceDist L hS hMs hZ ((CD.K hMs hZ).gap ⟨i - 1, hi⟩)
    ((CD.K hMs hZ).gap ⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩)
  have h1 := hred i j hsi hij hje
    (w.copy (hp i hi (by omega) (by omega)) (hq j hj (by omega)))
  rw [SimpleGraph.Walk.length_copy] at h1
  have h2 : (w.length : ℤ) ≤ ((CD.K hMs hZ).faceDist ((CD.K hMs hZ).gap ⟨i - 1, hi⟩)
      ((CD.K hMs hZ).gap ⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩) : ℤ) := by exact_mod_cast hw
  linarith
end BlueArc
end GNW.CMap.TorusCoords
end

-- === MOD 224: GNW.TorusFiveRedBlueFact1 ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
section Height
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
theorem exists_height_norm (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) {n : ℕ}
    {S : M.VFCurve n} (hS : S.IsSimple)
    (hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) :
    ∃ ψ : τ.cover.Face → ℤ, τ.IsHeight A ψ ∧ ∀ k, ψ (τ.lGap S k).1 = k := by
  obtain ⟨h, hrot, hsh⟩ := exists_height hτ A hA.balanced
  have hH : τ.IsHeight A h := ⟨hrot, hsh⟩
  have hpos : PosCross S A := fun i => sixa_sum_sector_flow_of_tight hτ hA S hSA i
  have hL : ∀ k : ℤ, h (τ.lGap S k).1 = h (τ.lGap S 0).1 + k := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ i ih => rw [hH.lGap_succ hS hpos, ih]; ring
    | pred i ih =>
      have h1 := hH.lGap_succ hS hpos (-(i : ℤ) - 1)
      rw [sub_add_cancel, ih] at h1
      linarith
  refine ⟨fun F => h F + -h (τ.lGap S 0).1, hH.add_const _, fun k => ?_⟩
  show h (τ.lGap S k).1 + -h (τ.lGap S 0).1 = k
  rw [hL k]; ring
end Height
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem fact1_general (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar)
    (hH : ¬ G.IsHamiltonian) (ρ : G.RotationSystem) (hT : ρ.toCMap.IsTorus)
    {τ : ρ.toCMap.TorusCoords} (hτ : τ.IsGood) (hZ : τ.ZeroClassBd)
    {A B : Finset G.Dart} (hA : ρ.toCMap.IsFamily A) (hB : ρ.toCMap.IsFamily B)
    {a : ℤ × ℤ} (hcyc : ∀ C ∈ ρ.toCMap.famCycles A, τ.cls C = a)
    {k : ℕ} (hk : (ρ.toCMap.famCycles A).card = k) (hk2 : 2 ≤ k)
    {n : ℕ} (S : ρ.toCMap.VFCurve n) (hS : S.IsSimple)
    (hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hSB : det (τ.cls B) (τ.curveCls S) = det (τ.cls A) (τ.curveCls S))
    (hd : τ.cls A - τ.cls B = τ.curveCls S)
    {T : ℤ × ℤ} (hTΓ : det T (τ.curveCls S) = 1) :
    τ.Fact1 A T S k := by
  classical
  intro x a' b' hblue hxa hbx
  obtain ⟨hab, hlen, p, hp⟩ := hblue
  have hMs := ρ.toCMap_isSimple
  have hZc : S.cut.IsSphere := cut_isSphere_of_tight hT hτ hA hS hSA
  have hAB : det (τ.cls A) (τ.cls B) ≠ 0 := by
    have hB' : τ.cls B = τ.cls A - τ.curveCls S := by rw [← hd, sub_sub_cancel]
    rw [hB', det_sub_right, det_self, ← hSA]
    push_cast
    omega
  have hkN : (k : ℤ) ≤ n + 1 := by
    have h1 : ((n + 1 : ℕ) : ℤ) = (k : ℤ) * det a (τ.curveCls S) := by
      rw [hSA, cls_eq_card_smul hA hcyc, hk]
      simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    push_cast at h1
    have hk0 : (2 : ℤ) ≤ k := by exact_mod_cast hk2
    have hpos : 0 < det a (τ.curveCls S) := by
      by_contra hc
      push_neg at hc
      nlinarith
    nlinarith
  obtain ⟨ψ, hψ, hψL⟩ := exists_height_norm hτ hA hS hSA
  obtain ⟨BA⟩ := exists_blueArc hτ hZ hA hB.balanced hAB S hS hSA hTΓ hψ hψL
    (u := b') (v := a' - 1) (by omega) (by omega) p (by omega)
  obtain ⟨CD⟩ := BA.CA.exists_cylDisc hS
  have hKk := BA.Kk_eq CD hS
  have h1 := BA.v_le_c
  have h2 := BA.c_le_v0
  have h3 := BA.v0_le_u0
  have h4' := BA.u0_le
  have h5 := BA.le_u
  by_contra hno
  push_neg at hno
  apply hH
  obtain ⟨s, hs⟩ : ∃ s : ℕ, (s : ℤ) = x + (n + 1) - BA.v0 :=
    ⟨(x + (n + 1) - BA.v0).toNat, Int.toNat_of_nonneg (by linarith)⟩
  have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hred : ∀ i j : ℕ, s ≤ i → i ≤ j → j < s + k - 1 →
      ∀ q : (τ.stripGraph S).Walk (τ.lGap S (BA.v0 + i))
        (τ.rGap S T (BA.v0 + j - det (τ.cls A) T)), (j : ℤ) - i + 2 ≤ q.length := by
    intro i j hsi hij hje q
    by_contra hlt
    push_neg at hlt
    have hj' : (j : ℤ) ≤ s + k - 2 := by
      have : j + 1 ≤ s + k - 1 := hje
      omega
    have hR : τ.IsRedG A T S (BA.v0 + i) (BA.v0 + j) := by
      refine ⟨by push_cast; omega, by push_cast; omega, q, by push_cast; omega⟩
    refine hno _ _ hR ⟨-1, ?_, ?_⟩
    · push_cast; omega
    · push_cast; omega
  exact fold_core h4 hnp ρ hT hτ hA hcyc hk S hS hSA BA.CA BA.apos CD hZc
    (s := s) (e := s + k - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (BA.hdist CD hS hMs hZc (by omega) (by omega) hred)
end GNW.CMap.TorusCoords
end

-- === MOD 225: GNW.TorusFiveRedBlueMain ===
section
namespace GNW.CMap.TorusCoords
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
namespace FiveData
variable {ρ : G.RotationSystem} {τ : ρ.toCMap.TorusCoords} (F : FiveData ρ τ)
theorem redBlue_main (hH : ¬ G.IsHamiltonian) {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0)
    (hS0 : S0.IsSimple) (hS0N : ((n0 + 1 : ℕ) : ℤ) = det (τ.cls F.A) (τ.curveCls F.S))
    (hS0Γ : τ.curveCls S0 = τ.curveCls F.S) :
    (∀ x : ℤ, ∃ u v, F.IsRed S0 u v ∧ x ≤ u ∧ v ≤ x + ((F.k : ℤ) - 1) - 1) ∧
    (∀ y : ℤ, ∃ a b, F.IsBlue S0 a b ∧ y ≤ a ∧ b ≤ y + ((F.ℓ : ℤ) - 1) - 1) := by
  have hSN : ((n0 + 1 : ℕ) : ℤ) = det (τ.cls F.A) (τ.curveCls S0) := by rw [hS0Γ]; exact hS0N
  have hSB0 : det (τ.cls F.B) (τ.curveCls S0) = det (τ.cls F.A) (τ.curveCls S0) := by
    rw [hS0Γ]; exact F.hSB
  have hd0 : τ.cls F.A - τ.cls F.B = τ.curveCls S0 := by rw [hS0Γ]; exact F.hd
  have hT0 : det F.T (τ.curveCls S0) = 1 := by rw [hS0Γ]; exact F.hTΓ
  have h1 := fact1_general F.h4 F.hnp hH ρ F.hT F.hτ F.hZ F.hA F.hB F.hcA F.hk F.hk2 S0 hS0 hSN
    hSB0 hd0 hT0
  obtain ⟨hT', hτ', hZ', hB', hA', hcyc', hk', hSr, hSA', hSB', hd', hTΓ'⟩ :=
    F.mirror_hyps S0 hS0 hS0N hS0Γ
  have h1' := fact1_general F.h4 F.hnp hH ρ.reverse hT' (τ := τ.mirror) hτ' hZ' hB' hA' hcyc' hk'
    F.hℓ2 S0.reverse hSr hSA' hSB' hd' hTΓ'
  refine F.redBlue_of_facts S0 hS0N ?_ (F.fact2_of_mirror S0 hS0 hS0Γ h1')
    (F.red0 hH S0 hS0 hS0N hS0Γ)
  intro x a b hb hx hb'
  obtain ⟨u, v, hr, hin⟩ := h1 x a b ((F.isBlue_iff S0 a b).1 hb) hx hb'
  exact ⟨u, v, (F.isRed_iff S0 u v).2 hr, hin⟩
end FiveData
end GNW.CMap.TorusCoords
end

-- === MOD 226: GNW.TorusFiveShortMain ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
namespace TightSetup
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
  (St : τ.TightSetup)
lemma fs_reach_row {g h : St.Gap} (hgh : Relation.ReflTransGen St.gArc g h) :
    ∀ t, St.gRow h ≤ t → t ≤ St.gRow g → ∃ g', Relation.ReflTransGen St.gArc g g' ∧
      Relation.ReflTransGen St.gArc g' h ∧ St.gRow g' = t := by
  induction hgh using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro t h1 h2
    exact ⟨h, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl, by omega⟩
  | head hab hbc ih =>
    rename_i a b
    intro t h1 h2
    by_cases ht : t ≤ St.gRow b
    · obtain ⟨g', h3, h4, h5⟩ := ih t h1 ht
      exact ⟨g', h3.head hab, h4, h5⟩
    · have := (St.gArc_row hab).2
      exact ⟨a, Relation.ReflTransGen.refl, hbc.head hab, by omega⟩
end TightSetup
namespace FiveData
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ρ : G.RotationSystem} {τ : ρ.toCMap.TorusCoords} (F : FiveData ρ τ)
lemma fs_sep {R : Set F.coverRowGraph.X} (hR : F.coverRowGraph.IsSep R) :
    F.setup.FsSep F.T R :=
  ⟨hR.closed, hR.periodic, hR.shiftT, hR.strictT, hR.row_in, hR.row_out⟩
lemma fs_det_AB : det (τ.cls F.A) (τ.cls F.B) ≠ 0 := by
  have hB : τ.cls F.B = τ.cls F.A - τ.curveCls F.S := by rw [← F.hd]; abel
  rw [hB, det_sub_right, det_self, zero_sub, neg_ne_zero]
  have := F.N_pos
  omega
lemma fs_cross (F : FiveData ρ τ) : ∀ (m : ℕ) (S' : ρ.toCMap.VFCurve m) (c : G.Dart → ℤ), ρ.toCMap.BalancedN c →
    τ.pairN c = 0 → S'.crossingN (ρ.toCMap.flowN c) = 0 := by
  intro m S' c hc h0
  rw [crossingN_balancedN (S := S') F.hτ F.hZ F.hA.balanced F.hB.balanced F.fs_det_AB hc, h0,
    det_zero_left]
lemma fs_hne : τ.cls F.B ≠ τ.cls F.A := by
  intro h
  have h1 := F.hd
  rw [h, sub_self] at h1
  have := F.N_pos
  rw [← h1, det_zero_right] at this
  exact lt_irrefl 0 this
lemma fs_hσ : 0 ≤ det (τ.cls F.A) F.T := by
  have := F.hσk; have := F.hk2; omega
lemma fs_β : (F.k : ℤ) + F.ℓ - 1 ≤ det (τ.cls F.A) (τ.curveCls F.S - F.T) := by
  rw [det_sub_right]; exact F.hβ'
theorem fs_shortT (hH : ¬ G.IsHamiltonian) {R : Set F.coverRowGraph.X}
    (hR : F.coverRowGraph.IsSep R) {g h : F.coverRowGraph.X} (hg : g ∈ R)
    (hgh : F.coverRowGraph.Reach g h)
    (hl : (F.ℓ : ℤ) ≤ F.coverRowGraph.row g - F.coverRowGraph.row h) :
    F.coverRowGraph.add h (-F.coverRowGraph.T) ∈ R := by
  have hS := F.fs_sep hR
  obtain ⟨n, S, Λ, hSs, htr, hcS, hnS, hRight, hidx, hHo⟩ :=
    hS.exists_curve F.hτ F.hAspan F.hB F.hSB F.fs_hne F.hTΓ
  have hgh' : Relation.ReflTransGen F.setup.gArc g h := hgh
  have hl0 : (F.ℓ : ℤ) ≤ F.setup.gRow g - F.setup.gRow h := hl
  obtain ⟨g', hgg', hg'h, hg'row⟩ := F.setup.fs_reach_row hgh' (F.setup.gRow h + F.ℓ)
    (by omega) (by omega)
  have hg' : g' ∈ R := by
    clear hg'h hg'row
    induction hgg' with
    | refl => exact hg
    | tail _ hbc ih => exact hS.closed _ _ ih hbc
  obtain ⟨-, hblue⟩ := F.redBlue_main hH S hSs hnS hcS
  obtain ⟨a, b, ⟨hab, -, p, hp⟩, ha, hb⟩ := hblue (F.setup.gRow h + 1)
  have hk2 : (2 : ℤ) ≤ F.k := by exact_mod_cast F.hk2
  have hβ : (F.k : ℤ) + F.ℓ - 1 ≤ det (τ.cls F.setup.A) (F.setup.Y - F.T) := F.fs_β
  have hl' : (F.ℓ : ℤ) ≤ F.setup.gRow g - F.setup.gRow h := hl
  obtain ⟨Br, hBu, hBv⟩ := F.setup.fs_barrier_of_walk F.hAspan Λ hidx hHo F.T
    (u := b) (v := a - 1) (by omega) (by omega) p (le_trans hp (le_of_eq (by ring)))
  have hres := Br.reach_shift F.hτ hcS hnS F.hB F.hd F.hTΓ F.fs_hσ F.fs_cross
    ((hRight g').2 hg') (by rw [hBu, hg'row]; omega) (by rw [hBv, hg'row]; omega) hg'h
    (by rw [hBu]; omega) (by rw [hBv]; omega)
  exact (hRight _).1 hres
end FiveData
end GNW.CMap.TorusCoords
end

-- === MOD 227: GNW.TorusFiveShortJunction ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
namespace VFCurve
variable {n : ℕ} (S : M.VFCurve n)
lemma fsMem_sector_iff' (i : Fin (n + 1)) (d : D) :
    d ∈ S.sector i ↔ ∃ s, 1 ≤ s ∧ (M.σ ^ s) (S.inC i) = d ∧
      ∀ s', 1 ≤ s' → s' < s → (M.σ ^ s') (S.inC i) ≠ S.outC i := by
  rw [S.fsMem_sector_iff]
  constructor
  · rintro ⟨s, h1, h2, h3⟩
    exact ⟨s, h1, h3, fun s' h1' h2' => S.sectorLen_min i (by omega) (by omega)⟩
  · rintro ⟨s, h1, h3, hmin⟩
    refine ⟨s, h1, ?_, h3⟩
    by_contra h
    push_neg at h
    exact hmin _ (S.sectorLen_pos i) h (S.pow_sectorLen i)
end VFCurve
lemma fs_sector_eq {n₁ n₂ : ℕ} {S₁ : M.VFCurve n₁} {S₂ : M.VFCurve n₂} {i₁ : Fin (n₁ + 1)}
    {i₂ : Fin (n₂ + 1)} (hin : S₁.inC i₁ = S₂.inC i₂) (hout : S₁.outC i₁ = S₂.outC i₂) :
    S₁.sector i₁ = S₂.sector i₂ := by
  ext d
  rw [S₁.fsMem_sector_iff', S₂.fsMem_sector_iff', hin, hout]
lemma fs_mu_eq {n₁ n₂ : ℕ} {S₁ : M.VFCurve n₁} {S₂ : M.VFCurve n₂} (h₁ : S₁.IsSimple)
    (h₂ : S₂.IsSimple) {i₁ : Fin (n₁ + 1)} {i₂ : Fin (n₂ + 1)} (hin : S₁.inC i₁ = S₂.inC i₂)
    (hout : S₁.outC i₁ = S₂.outC i₂) {d : D} (hd : M.vert d = S₁.vertex i₁) :
    S₁.fsMu d = S₂.fsMu d := by
  have hd' : M.vert d = S₂.vertex i₂ := by
    rw [hd]; show M.vert (S₁.inC i₁) = M.vert (S₂.inC i₂); rw [hin]
  rw [S₁.fsMu_of_vert h₁ hd, S₂.fsMu_of_vert h₂ hd', fs_sector_eq hin hout]
namespace TorusCoords.TightSetup
variable {τ : M.TorusCoords} {St : τ.TightSetup}
public noncomputable def fsRowR (St : τ.TightSetup) (g : St.Gap) (m : ℕ) : List D :=
  (St.fsRowL g m).reverse.map M.α
lemma fsRowR_isVWalk (g : St.Gap) (m : ℕ) :
    M.IsVWalk (M.vert g.1.1) (St.fsRowR g m) (M.vert ((St.gNext ^ m) g).1.1) :=
  (St.fsRowL_isVWalk g m).reverse
lemma fsRowR_cls (g : St.Gap) (m : ℕ) :
    ((St.fsRowR g m).map τ.ω).sum = ((St.gNext ^ m) g).1.2 - g.1.2 := by
  unfold fsRowR
  rw [fsSum_rev_α _ τ.ω τ.ω_α, St.fsRowL_cls]
  abel
lemma fsRowR_cr {n : ℕ} (S : M.VFCurve n) (g : St.Gap) (m : ℕ) :
    S.fsCr (St.fsRowR g m) = ∑ j ∈ Finset.range m, S.fsCpt ((St.gNext ^ j) g).1.1 := by
  unfold fsRowR
  rw [S.fsCr_reverse, St.fsRowL_cr, neg_neg]
namespace FsLift
variable {n : ℕ} {S : M.VFCurve n}
public def shift (Λ : St.FsLift S) (w : ℤ × ℤ) : St.FsLift S where
  idx r := Λ.idx (r - det (τ.cls St.A) w)
  pos r := Λ.pos (r - det (τ.cls St.A) w) + w
  o r := Λ.o (r - det (τ.cls St.A) w)
  o_mem r := Λ.o_mem _
  o_vert r := Λ.o_vert _
  idx_succ r := by
    show Λ.idx (r + 1 - det (τ.cls St.A) w) = Λ.idx (r - det (τ.cls St.A) w) + 1
    rw [show r + 1 - det (τ.cls St.A) w = (r - det (τ.cls St.A) w) + 1 by ring, Λ.idx_succ]
  pos_succ r := by
    show Λ.pos (r + 1 - det (τ.cls St.A) w) + w =
      Λ.pos (r - det (τ.cls St.A) w) + w + τ.segDisp S (Λ.idx (r - det (τ.cls St.A) w))
    rw [show r + 1 - det (τ.cls St.A) w = (r - det (τ.cls St.A) w) + 1 by ring, Λ.pos_succ]
    abel
  row r := by
    show St.lev (Λ.o (r - det (τ.cls St.A) w)) (Λ.pos (r - det (τ.cls St.A) w) + w) = r
    rw [St.lev_shift, Λ.row]
    ring
lemma gNext_pow_gAdd (x : St.Gap) (w : ℤ × ℤ) (j : ℕ) :
    (St.gNext ^ j) (St.gAdd x w) = St.gAdd ((St.gNext ^ j) x) w := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', Perm.mul_apply, Perm.mul_apply, ih, St.gNext_add]
lemma shift_sep (Λ : St.FsLift S) (w : ℤ × ℤ) (r : ℤ) :
    (Λ.shift w).sep r = St.gAdd (Λ.sep (r - det (τ.cls St.A) w)) w := rfl
lemma right_shift (Λ : St.FsLift S) (w : ℤ × ℤ) (x : St.Gap) :
    (Λ.shift w).Right x ↔ Λ.Right (St.gAdd x (-w)) := by
  have hrow : St.gRow (St.gAdd x (-w)) = St.gRow x - det (τ.cls St.A) w := by
    rw [St.gRow_add, det_neg_right]; ring
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [hrow]
    conv_rhs => rw [← hm]
    rw [shift_sep, gNext_pow_gAdd, St.gAdd_add, add_neg_cancel, St.gAdd_zero]
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [hrow] at hm
    rw [shift_sep, gNext_pow_gAdd, hm, St.gAdd_add, neg_add_cancel, St.gAdd_zero]
end FsLift
section Junction
variable {na nb nc : ℕ} {Sa : M.VFCurve na} {Sb : M.VFCurve nb} {Sc : M.VFCurve nc}
private lemma fs_pow_eq_ne {g : St.Gap} {a b : ℤ} (h : (St.gNext ^ a) g = (St.gNext ^ b) g)
    (hab : a ≠ b) : False := by
  have : (St.gNext ^ (a - b)) g = g := by
    rw [show a - b = -b + a by ring, zpow_add, Perm.mul_apply, h, ← Perm.mul_apply, ← zpow_add,
      neg_add_cancel, zpow_zero, Perm.one_apply]
  exact St.gNext_pow_ne g (a - b) (sub_ne_zero.2 hab) this
theorem FsLift.junction (Λa : St.FsLift Sa) (Λb : St.FsLift Sb) (Λc : St.FsLift Sc)
    (hSa : Sa.IsSimple) (hSb : Sb.IsSimple) (hSc : Sc.IsSimple)
    (hta : St.FsTransverse Sa) (htb : St.FsTransverse Sb) (htc : St.FsTransverse Sc)
    (hcross : ∀ (m : ℕ) (S' : M.VFCurve m) (c : D → ℤ), M.BalancedN c → τ.pairN c = 0 →
      S'.crossingN (M.flowN c) = 0)
    (t : ℤ)
    (hac : Λa.sep t = Λc.sep t) (hac1 : Sa.inC (Λa.idx t) = Sc.inC (Λc.idx t))
    (hac2 : Sa.outC (Λa.idx t) = Sc.outC (Λc.idx t))
    (hbc : Λb.sep (t + 1) = Λc.sep (t + 1)) (hbc1 : Sb.inC (Λb.idx (t + 1)) = Sc.inC (Λc.idx (t + 1)))
    (hbc2 : Sb.outC (Λb.idx (t + 1)) = Sc.outC (Λc.idx (t + 1)))
    {g h : St.Gap} (hg : Λa.Right g) (hgr : St.gRow g = t + 1) (hhr : St.gRow h = t)
    (hgh : St.gArc g h) : Λb.Right h := by
  by_contra hcon
  have hha : Λa.Right h := Λa.right_closed hSa hta (hcross _ _) hg hgh
  have hgb : ¬ Λb.Right g := fun h' => hcon (Λb.right_closed hSb htb (hcross _ _) h' hgh)
  obtain ⟨m, hm⟩ := hg
  rw [hgr] at hm
  obtain ⟨m₂, hm₂⟩ := hha
  rw [hhr, hac] at hm₂
  obtain ⟨x, hx, hsrc, htgt, hpos⟩ := hgh
  rcases hx with ⟨v, rfl⟩ | ⟨e, rfl⟩
  ·
    dsimp only at hsrc htgt hpos
    obtain ⟨hgA, h1⟩ := vIn_spec hsrc
    obtain ⟨hhA, h2⟩ := vOut_spec htgt
    have he : h.1.1 = M.rowNext St.A g.1.1 := St.hA.eq_rowNext hgA hhA (h2.trans h1.symm)
    have hz : h.1.2 = g.1.2 + τ.ω g.1.1 := by
      rw [hpos]; simp only [arcCls, hsrc, nodeVolt, labVolt, add_zero]
    have hh : h = St.gNext g := Subtype.ext (Prod.ext he hz)
    rw [hh, St.gRow_next] at hhr
    omega
  dsimp only at hsrc htgt hpos
  obtain ⟨hgA, h1⟩ := vIn_spec hsrc
  obtain ⟨hhA, h2⟩ := vOut_spec htgt
  have hz : h.1.2 = g.1.2 + τ.ω g.1.1 + τ.ω e := by
    rw [hpos]; simp only [arcCls, hsrc, nodeVolt, labVolt, add_assoc]
  obtain ⟨k', hk'⟩ := St.gSame_row (Λb.sep t) h (by rw [Λb.sep_row, hhr])
  have hk'neg : k' < 0 := by
    by_contra h0
    apply hcon
    refine ⟨k'.toNat, ?_⟩
    rw [hhr, ← zpow_natCast, Int.toNat_of_nonneg (show (0 : ℤ) ≤ k' by omega)]
    exact hk'
  set m' := (-k').toNat with hm'def
  have hm'1 : 1 ≤ m' := by omega
  have hm' : (St.gNext ^ m') h = Λb.sep t := by
    rw [← hk', ← Perm.mul_apply, ← zpow_natCast, ← zpow_add, hm'def,
      Int.toNat_of_nonneg (show (0 : ℤ) ≤ -k' by omega), neg_add_cancel, zpow_zero, Perm.one_apply]
  obtain ⟨k₃, hk₃⟩ := St.gSame_row g (Λc.sep (t + 1)) (by rw [Λc.sep_row, hgr])
  have hk₃pos : 1 ≤ k₃ := by
    by_contra h0
    apply hgb
    refine ⟨(-k₃).toNat, ?_⟩
    rw [hgr, hbc, ← hk₃, ← Perm.mul_apply, ← zpow_natCast,
      Int.toNat_of_nonneg (show (0 : ℤ) ≤ -k₃ by omega), ← zpow_add, neg_add_cancel, zpow_zero,
      Perm.one_apply]
  set m₃ := k₃.toNat with hm₃def
  have hm₃ : (St.gNext ^ m₃) g = Λc.sep (t + 1) := by
    rw [← hk₃, hm₃def, ← zpow_natCast, Int.toNat_of_nonneg (show (0 : ℤ) ≤ k₃ by omega)]
  have hm₃1 : 1 ≤ m₃ := by omega
  have hP : M.IsVWalk (M.vert g.1.1) [g.1.1, e] (M.vert h.1.1) := ⟨rfl, h1.symm, h2.symm⟩
  have hPc : ([g.1.1, e].map τ.ω).sum = h.1.2 - g.1.2 := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hz]
    abel
  have hgN : (St.gNext g).1.1 = M.rowNext St.A g.1.1 := rfl
  have hvgN : M.vert (St.gNext g).1.1 = M.vert e := by
    rw [hgN, St.hA.vert_rowNext hgA, h1]
  have hve : M.vert (M.α e) = M.vert h.1.1 := h2.symm
  have hcrP : ∀ {k : ℕ} (S : M.VFCurve k), S.fsCr [g.1.1, e] = S.fsCpt g.1.1 + S.fsCpt e := by
    intro k S
    rw [VFCurve.fsCr_cons, VFCurve.fsCr_cons, VFCurve.fsCr_nil, add_zero]
  obtain ⟨La, hLa, hLac, hLacr⟩ := Λa.exists_link hSa (r := t + 1) (r' := t) (by omega) (by omega)
  obtain ⟨Lb, hLb, hLbc, hLbcr⟩ := Λb.exists_link hSb (r := t + 1) (r' := t) (by omega) (by omega)
  obtain ⟨Lc, hLc, hLcc, hLccr⟩ := Λc.exists_link hSc (r := t + 1) (r' := t) (by omega) (by omega)
  have hva : ∀ r, M.vert (Λa.sep r).1.1 = Sa.vertex (Λa.idx r) := fun r => Λa.o_vert r
  have hvb : ∀ r, M.vert (Λb.sep r).1.1 = Sb.vertex (Λb.idx r) := fun r => Λb.o_vert r
  have hvc : ∀ r, M.vert (Λc.sep r).1.1 = Sc.vertex (Λc.idx r) := fun r => Λc.o_vert r
  have hsep_pos : ∀ {k : ℕ} {S : M.VFCurve k} (Λ : St.FsLift S) (r : ℤ), (Λ.sep r).1.2 = Λ.pos r :=
    fun _ _ => rfl
  have hgNpos : (St.gNext g).1.2 = g.1.2 + τ.ω g.1.1 := rfl
  have hsum2 : ∀ (L₁ L₂ L₃ : List D), ((L₁ ++ L₂ ++ L₃).map τ.ω).sum =
      (L₁.map τ.ω).sum + (L₂.map τ.ω).sum + (L₃.map τ.ω).sum := by
    intro L₁ L₂ L₃; simp only [List.map_append, List.sum_append]
  have hcr3 : ∀ {k : ℕ} (S : M.VFCurve k) (L₁ L₂ L₃ : List D),
      S.fsCr (L₁ ++ L₂ ++ L₃) = S.fsCr L₁ + S.fsCr L₂ + S.fsCr L₃ := by
    intro k S L₁ L₂ L₃; simp only [VFCurve.fsCr_append]
  have hcr1 : ∀ {k : ℕ} (S : M.VFCurve k) (d : D), S.fsCr [d] = S.fsCpt d := by
    intro k S d; rw [VFCurve.fsCr_cons, VFCurve.fsCr_nil, add_zero]
  have compA : h = Λa.sep t → Sa.fsCpt g.1.1 + Sa.fsCpt e =
      -∑ j ∈ Finset.range m, Sa.fsCpt ((St.gNext ^ j) (Λa.sep (t + 1))).1.1 := by
    intro hht
    have hw := St.fsRowL_isVWalk (Λa.sep (t + 1)) m
    rw [hm, hva] at hw
    have hw2 : M.IsVWalk (M.vert g.1.1) (St.fsRowL (Λa.sep (t + 1)) m ++ La) (M.vert h.1.1) := by
      have := hw.append hLa
      rw [hht, hva]; exact this
    have hcl : ([g.1.1, e].map τ.ω).sum = ((St.fsRowL (Λa.sep (t + 1)) m ++ La).map τ.ω).sum := by
      rw [hPc, List.map_append, List.sum_append, St.fsRowL_cls, hm, hLac, hht, hsep_pos,
        hsep_pos]
      abel
    have := Sa.fsCr_eq_of_walks τ (hcross _ Sa) hP hw2 hcl
    rw [hcrP, VFCurve.fsCr_append, St.fsRowL_cr, hLacr, add_zero] at this
    exact this
  have hce : ∀ {k : ℕ} (S : M.VFCurve k) (d : D), S.fsCpt d = S.fsMu d - S.fsMu (M.α d) :=
    fun _ _ => rfl
  rcases (show m₃ = 1 ∨ 2 ≤ m₃ by omega) with h3 | h3
  ·
    have hgN1 : St.gNext g = Λc.sep (t + 1) := by rw [← hm₃, h3, pow_one]
    have hpb : Λb.pos (t + 1) = g.1.2 + τ.ω g.1.1 := by
      rw [← hsep_pos, hbc, ← hgN1]; rfl
    have hpc : Λc.pos (t + 1) = g.1.2 + τ.ω g.1.1 := by
      rw [← hsep_pos, ← hgN1]; rfl
    have hve2 : M.vert e = Sb.vertex (Λb.idx (t + 1)) := by
      rw [← hvgN, hgN1, ← hbc, hvb]
    have hw1 : M.IsVWalk (M.vert g.1.1) [g.1.1] (Sb.vertex (Λb.idx (t + 1))) :=
      ⟨rfl, by show M.head g.1.1 = _; rw [h1, hve2]⟩
    have hwb := St.fsRowL_isVWalk h m'
    rw [hm', hvb] at hwb
    have hPb : M.IsVWalk (M.vert g.1.1) ([g.1.1] ++ Lb ++ St.fsRowL h m') (M.vert h.1.1) :=
      (hw1.append hLb).append hwb
    have hclb : ([g.1.1, e].map τ.ω).sum = (([g.1.1] ++ Lb ++ St.fsRowL h m').map τ.ω).sum := by
      rw [hPc, hsum2, hLbc, St.fsRowL_cls, hm', hsep_pos, hpb]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      abel
    have eb := Sb.fsCr_eq_of_walks τ (hcross _ Sb) hP hPb hclb
    rw [hcrP, hcr3, hcr1, hLbcr, St.fsRowL_cr] at eb
    have hb1 := htb.cpt_le_sum h hm'1
    have hb2 := htb.mu_le hhA hve
    have hb3 := htb.cpt_eq hhA
    have hb4 := Sb.fsMu_nonneg e
    have hb5 := hce Sb e
    have hmub : Sb.fsMu e = 0 := by linarith
    have hmuc : Sc.fsMu e = 0 := by
      rw [← fs_mu_eq hSb hSc hbc1 hbc2 hve2]; exact hmub
    have hve3 : M.vert e = Sc.vertex (Λc.idx (t + 1)) := by rw [← hvgN, hgN1, hvc]
    have hw1c : M.IsVWalk (M.vert g.1.1) [g.1.1] (Sc.vertex (Λc.idx (t + 1))) :=
      ⟨rfl, by show M.head g.1.1 = _; rw [h1, hve3]⟩
    have hwc := fsRowR_isVWalk (Λc.sep t) m₂
    rw [hm₂, hvc] at hwc
    have hPc' : M.IsVWalk (M.vert g.1.1) ([g.1.1] ++ Lc ++ St.fsRowR (Λc.sep t) m₂)
        (M.vert h.1.1) := (hw1c.append hLc).append hwc
    have hclc : ([g.1.1, e].map τ.ω).sum =
        (([g.1.1] ++ Lc ++ St.fsRowR (Λc.sep t) m₂).map τ.ω).sum := by
      rw [hPc, hsum2, hLcc, fsRowR_cls, hm₂, hsep_pos, hpc]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      abel
    have ec := Sc.fsCr_eq_of_walks τ (hcross _ Sc) hP hPc' hclc
    rw [hcrP, hcr3, hcr1, hLccr, fsRowR_cr] at ec
    have hc1 := htc.sum_cpt_nonneg (Λc.sep t) m₂
    have hc2 := Sc.fsMu_nonneg (M.α e)
    have hc5 := hce Sc e
    have hmuαc : Sc.fsMu (M.α e) = 0 := by linarith
    have hm₂0 : m₂ = 0 := by
      by_contra h0
      have h6 := htc.cpt_le_sum (Λc.sep t) (m := m₂) (by omega)
      have h7 := htc.one_le_cpt (Λc.o_mem t) (Λc.o_vert t)
      have h8 : Sc.fsCpt (Λc.sep t).1.1 = Sc.fsCpt (Λc.o t) := rfl
      linarith
    have hht : h = Λc.sep t := by rw [← hm₂, hm₂0, pow_zero, Perm.one_apply]
    have hvα : M.vert (M.α e) = Sa.vertex (Λa.idx t) := by rw [hve, hht, ← hac, hva]
    have hmuαa : Sa.fsMu (M.α e) = 0 := by
      rw [fs_mu_eq hSa hSc hac1 hac2 hvα]; exact hmuαc
    have ea := compA (hht.trans hac.symm)
    have ha1 := hta.cpt_nonneg hgA
    have ha2 := Sa.fsMu_nonneg e
    have ha3 := hta.sum_cpt_nonneg (Λa.sep (t + 1)) m
    have ha4 := hce Sa e
    have ha5 := hta.one_le_cpt (Λa.o_mem (t + 1)) (Λa.o_vert (t + 1))
    have ha6 : Sa.fsCpt (Λa.sep (t + 1)).1.1 = Sa.fsCpt (Λa.o (t + 1)) := rfl
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have hg0 : g = Λa.sep (t + 1) := by rw [← hm, h0, pow_zero, Perm.one_apply]
      have e1 : Sa.fsCpt g.1.1 = Sa.fsCpt (Λa.o (t + 1)) := by rw [hg0]; rfl
      rw [h0] at ea
      simp only [Finset.range_zero, Finset.sum_empty, neg_zero] at ea
      linarith
    · have := hta.cpt_le_sum (Λa.sep (t + 1)) (m := m) h0
      linarith
  · rcases Nat.eq_zero_or_pos m₂ with h20 | h20
    ·
      have hht : h = Λc.sep t := by rw [← hm₂, h20, pow_zero, Perm.one_apply]
      have ea := compA (hht.trans hac.symm)
      have hvα : M.vert (M.α e) = Sa.vertex (Λa.idx t) := by rw [hve, hht, ← hac, hva]
      have hmuα : Sa.fsMu (M.α e) = Sc.fsMu (M.α e) := fs_mu_eq hSa hSc hac1 hac2 hvα
      have ha2 := Sa.fsMu_nonneg e
      have ha3 := hta.sum_cpt_nonneg (Λa.sep (t + 1)) m
      have ha4 := hce Sa e
      have ha5 := hta.one_le_cpt (Λa.o_mem (t + 1)) (Λa.o_vert (t + 1))
      have ha6 : Sa.fsCpt (Λa.sep (t + 1)).1.1 = Sa.fsCpt (Λa.o (t + 1)) := rfl
      have ha7 := hta.cpt_nonneg hgA
      have hge : 1 ≤ Sa.fsMu (M.α e) := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · have hg0 : g = Λa.sep (t + 1) := by rw [← hm, h0, pow_zero, Perm.one_apply]
          have e1 : Sa.fsCpt g.1.1 = Sa.fsCpt (Λa.o (t + 1)) := by rw [hg0]; rfl
          rw [h0] at ea
          simp only [Finset.range_zero, Finset.sum_empty, neg_zero] at ea
          linarith
        · have h4 := hta.cpt_le_sum (Λa.sep (t + 1)) (m := m) h0
          linarith
      have hw := fsRowR_isVWalk g m₃
      rw [hm₃, hvc] at hw
      have hw2 : M.IsVWalk (M.vert g.1.1) (St.fsRowR g m₃ ++ Lc) (M.vert h.1.1) := by
        have := hw.append hLc
        rw [hht, hvc]; exact this
      have hcl : ([g.1.1, e].map τ.ω).sum = ((St.fsRowR g m₃ ++ Lc).map τ.ω).sum := by
        rw [hPc, List.map_append, List.sum_append, fsRowR_cls, hm₃, hLcc, hht, hsep_pos,
          hsep_pos]
        abel
      have ec := Sc.fsCr_eq_of_walks τ (hcross _ Sc) hP hw2 hcl
      rw [hcrP, VFCurve.fsCr_append, fsRowR_cr, hLccr, add_zero] at ec
      have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range m₃ := by
        intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rw [Finset.mem_range]; omega
      have h01 := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun j => Sc.fsCpt ((St.gNext ^ j) g).1.1)
        (fun j _ _ => htc.cpt_nonneg ((St.gNext ^ j) g).2)
      rw [Finset.sum_pair (by norm_num)] at h01
      simp only [pow_zero, Perm.one_apply, pow_one] at h01
      have hc3 := htc.cpt_eq (St.gNext g).2
      have hc4 := htc.mu_le (St.gNext g).2 (d := e) hvgN.symm
      have hc5 := hce Sc e
      linarith
    ·
      have hsymrow : St.gRow (St.gNext.symm h) = St.gRow h := by
        have := St.gRow_next (St.gNext.symm h)
        rw [Equiv.apply_symm_apply] at this
        exact this.symm
      have hRs : Λc.Right (St.gNext.symm h) := by
        refine ⟨m₂ - 1, ?_⟩
        rw [hsymrow, hhr]
        apply St.gNext.injective
        rw [Equiv.apply_symm_apply, ← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel h20, hm₂]
      have hsrc' : M.vIn St.A (M.vert (M.α e)) = Sum.inl (M.rowPrev St.A h.1.1) := by
        rw [hve, St.hA.vIn_vert hhA]
      have harc' : St.gArc (St.gNext.symm h) (St.gNext g) := by
        refine ⟨⟨M.vIn St.A (M.vert (M.α e)), some (M.α e), M.vOut St.A (M.head (M.α e))⟩,
          Or.inr ⟨M.α e, rfl⟩, hsrc', ?_, ?_⟩
        · show M.vOut St.A (M.head (M.α e)) = Sum.inl (M.rowNext St.A g.1.1)
          have e1 : M.head (M.α e) = M.vert (M.rowNext St.A g.1.1) := by
            rw [St.hA.vert_rowNext hgA, h1]; simp [head]
          rw [e1, St.hA.vOut_vert (St.hA.rowNext_mem hgA)]
        · show g.1.2 + τ.ω g.1.1 = (h.1.2 - τ.ω (M.rowPrev St.A h.1.1)) +
            M.arcCls τ.ω ⟨M.vIn St.A (M.vert (M.α e)), some (M.α e), M.vOut St.A (M.head (M.α e))⟩
          simp only [arcCls, hsrc', nodeVolt, labVolt, τ.ω_α]
          rw [hz]
          abel
      obtain ⟨m₄, hm₄⟩ := Λc.right_closed hSc htc (hcross _ _) hRs harc'
      rw [St.gRow_next, hgr, ← zpow_natCast] at hm₄
      have e2 : (St.gNext ^ ((1 : ℤ) - m₃)) (Λc.sep (t + 1)) = St.gNext g := by
        rw [← hm₃, ← Perm.mul_apply, ← zpow_natCast, ← zpow_add, sub_add_cancel, zpow_one]
      exact fs_pow_eq_ne (hm₄.trans e2.symm) (by omega)
end Junction
end TorusCoords.TightSetup
end GNW.CMap
end

-- === MOD 228: GNW.TorusFiveShortTwo ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
namespace TightSetup
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
  {St : τ.TightSetup}
lemma fs_reach_add {x y : St.Gap} (h : Relation.ReflTransGen St.gArc x y) (w : ℤ × ℤ) :
    Relation.ReflTransGen St.gArc (St.gAdd x w) (St.gAdd y w) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (St.gArc_add _ _ w hbc)
namespace FsLift
variable {n : ℕ} {S : M.VFCurve n}
lemma right_reach (Λ : St.FsLift S) (hS : S.IsSimple) (htr : St.FsTransverse S)
    (hcross : ∀ c : D → ℤ, M.BalancedN c → τ.pairN c = 0 → S.crossingN (M.flowN c) = 0)
    {x y : St.Gap} (hx : Λ.Right x) (h : Relation.ReflTransGen St.gArc x y) : Λ.Right y := by
  induction h with
  | refl => exact hx
  | tail _ hbc ih => exact Λ.right_closed hS htr hcross ih hbc
lemma right_of_sep_eq {n₂ : ℕ} {S₂ : M.VFCurve n₂} (Λ₂ : St.FsLift S₂) (Λ : St.FsLift S)
    {x : St.Gap} (hx : Λ₂.Right x) (hsep : Λ₂.sep (St.gRow x) = Λ.sep (St.gRow x)) : Λ.Right x := by
  obtain ⟨k, hk⟩ := hx
  exact ⟨k, by rw [← hsep]; exact hk⟩
lemma right_of_sep_shift {n₂ : ℕ} {S₂ : M.VFCurve n₂} (Λ₂ : St.FsLift S₂) (Λ : St.FsLift S)
    (w : ℤ × ℤ) {x : St.Gap} (hx : Λ₂.Right x)
    (hsep : Λ₂.sep (St.gRow x) = St.gAdd (Λ.sep (St.gRow x - det (τ.cls St.A) w)) w) :
    Λ.Right (St.gAdd x (-w)) := by
  obtain ⟨k, hk⟩ := hx
  rw [hsep] at hk
  refine ⟨k, ?_⟩
  have hrow : St.gRow (St.gAdd x (-w)) = St.gRow x - det (τ.cls St.A) w := by
    rw [St.gRow_add, det_neg_right]; ring
  rw [hrow]
  conv_rhs => rw [← hk]
  rw [gNext_pow_gAdd, St.gAdd_add, add_neg_cancel, St.gAdd_zero]
end FsLift
end TightSetup
namespace FiveData
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ρ : G.RotationSystem} {τ : ρ.toCMap.TorusCoords} (F : FiveData ρ τ)
theorem fs_short2T (hH : ¬ G.IsHamiltonian) {R : Set F.coverRowGraph.X}
    (hR : F.coverRowGraph.IsSep R) {g h : F.coverRowGraph.X} (hg : g ∈ R)
    (hgh : F.coverRowGraph.Reach g h)
    (hl : 2 * ((F.ℓ : ℤ) - 1) ≤ F.coverRowGraph.row g - F.coverRowGraph.row h - 1) :
    F.coverRowGraph.add h (-(2 • F.coverRowGraph.T)) ∈ R := by
  have hS := F.fs_sep hR
  obtain ⟨n, S, Λ, hSs, htr, hcS, hnS, hRight, hidx, hHo⟩ :=
    hS.exists_curve F.hτ F.hAspan F.hB F.hSB F.fs_hne F.hTΓ
  have hcrossS := F.fs_cross n S
  have hgh' : Relation.ReflTransGen F.setup.gArc g h := hgh
  set j := F.setup.gRow h with hj
  have hl0 : 2 * ((F.ℓ : ℤ) - 1) ≤ F.setup.gRow g - j - 1 := hl
  have hk2 : (2 : ℤ) ≤ F.k := by exact_mod_cast F.hk2
  have hl2 : (2 : ℤ) ≤ F.ℓ := by exact_mod_cast F.hℓ2
  have hβ : (F.k : ℤ) + F.ℓ - 1 ≤ det (τ.cls F.setup.A) (F.setup.Y - F.T) := F.fs_β
  have hσ : 0 ≤ det (τ.cls F.setup.A) F.T := F.fs_hσ
  set σ := det (τ.cls F.setup.A) F.T with hσdef
  set β := det (τ.cls F.setup.A) (F.setup.Y - F.T) with hβdef
  obtain ⟨g', hgg', hg'h, hg'row⟩ := F.setup.fs_reach_row hgh' (j + 2 * F.ℓ - 1)
    (by omega) (by omega)
  have hg' : g' ∈ R := by
    clear hg'h hg'row
    induction hgg' with
    | refl => exact hg
    | tail _ hbc ih => exact hS.closed _ _ ih hbc
  have hg'Λ : Λ.Right g' := (hRight g').2 hg'
  obtain ⟨-, hblue⟩ := F.redBlue_main hH S hSs hnS hcS
  obtain ⟨a₁, b₁, ⟨hab₁, -, p₁, hp₁⟩, ha₁, hb₁⟩ := hblue (j + F.ℓ)
  obtain ⟨a₂, b₂, ⟨hab₂, -, p₂, hp₂⟩, ha₂, hb₂⟩ := hblue (j + 1 - σ)
  obtain ⟨Br₁, hBu₁, hBv₁⟩ := F.setup.fs_barrier_of_walk F.hAspan Λ hidx hHo F.T
    (u := b₁) (v := a₁ - 1) (by omega) (by omega) p₁ (le_trans hp₁ (le_of_eq (by ring)))
  obtain ⟨Br₂, hBu₂, hBv₂⟩ := F.setup.fs_barrier_of_walk F.hAspan Λ hidx hHo F.T
    (u := b₂) (v := a₂ - 1) (by omega) (by omega) p₂ (le_trans hp₂ (le_of_eq (by ring)))
  have hrowT : ∀ x : F.setup.Gap, F.setup.gRow (F.setup.gAdd x (-F.T)) = F.setup.gRow x - σ := by
    intro x; rw [F.setup.gRow_add, det_neg_right]; ring
  have hfin : Λ.Right (F.setup.gAdd (F.setup.gAdd h (-F.T)) (-F.T)) →
      F.coverRowGraph.add h (-(2 • F.coverRowGraph.T)) ∈ R := by
    intro hx
    have e : F.coverRowGraph.add h (-(2 • F.coverRowGraph.T)) =
        F.setup.gAdd (F.setup.gAdd h (-F.T)) (-F.T) := by
      apply Subtype.ext
      show (h.1.1, h.1.2 + -(2 • F.T)) = (h.1.1, h.1.2 + -F.T + -F.T)
      rw [two_smul, neg_add, add_assoc]
    rw [e]
    exact (hRight _).1 hx
  rcases (show b₂ + σ + 1 ≤ a₁ - 1 ∨ b₂ + σ = a₁ - 1 by omega) with hna | hadj
  ·
    obtain ⟨g₁, hg'g₁, hg₁h, hg₁row⟩ := F.setup.fs_reach_row hg'h (a₁ - 1) (by omega)
      (by omega)
    have h1 := Br₁.reach_shift F.hτ hcS hnS F.hB F.hd F.hTΓ F.fs_hσ F.fs_cross hg'Λ
      (by rw [hBu₁, hg'row]; omega) (by rw [hBv₁, hg'row]; omega) hg'g₁
      (by rw [hBu₁, hg₁row]; omega) (by rw [hBv₁, hg₁row])
    obtain ⟨g₂, hg₁g₂, hg₂h, hg₂row⟩ := F.setup.fs_reach_row hg₁h (b₂ + σ + 1) (by omega)
      (by omega)
    have h2 : Λ.Right (F.setup.gAdd g₂ (-F.T)) :=
      Λ.right_reach hSs htr hcrossS h1 (TightSetup.fs_reach_add hg₁g₂ _)
    have h3 := Br₂.reach_shift F.hτ hcS hnS F.hB F.hd F.hTΓ F.fs_hσ F.fs_cross h2
      (by rw [hBu₂, hrowT g₂, hg₂row]; omega) (by rw [hBv₂, hrowT g₂, hg₂row]; omega)
      (TightSetup.fs_reach_add hg₂h _) (by rw [hBu₂, hrowT h]; omega)
      (by rw [hBv₂, hrowT h]; omega)
    exact hfin h3
  ·
    set t := a₁ - 1 with ht
    obtain ⟨m₁, S₁, Λ₁, hS₁, htr₁, hsame₁, hshift₁, -, hcT₁⟩ :=
      Br₁.exists_curve F.hτ hcS hnS F.hB F.hd F.hTΓ F.fs_hσ
    obtain ⟨m₂, S₂, Λ₂', hS₂, htr₂, hsame₂, hshift₂, hcS₂, -⟩ :=
      Br₂.exists_curve F.hτ hcS hnS F.hB F.hd F.hTΓ F.fs_hσ
    have hac : Λ₁.sep t = (Λ.shift F.T).sep t := by
      rw [hshift₁ t (by rw [hBu₁]; omega) (by rw [hBv₁])]; rfl
    have hac' := hcT₁ t (by rw [hBu₁]; omega) (by rw [hBv₁])
    have hbc : (Λ₂'.shift F.T).sep (t + 1) = (Λ.shift F.T).sep (t + 1) := by
      show F.setup.gAdd (Λ₂'.sep (t + 1 - σ)) F.T = F.setup.gAdd (Λ.sep (t + 1 - σ)) F.T
      rw [hsame₂ (t + 1 - σ) (by rw [hBu₂]; omega) (by rw [hBv₂]; omega)]
    have hbc' := hcS₂ (t + 1 - σ) (by rw [hBu₂]; omega) (by rw [hBv₂]; omega)
    have hP : ∀ x, Relation.ReflTransGen F.setup.gArc g' x →
        Λ₁.Right x ∧ (F.setup.gRow x ≤ t → (Λ₂'.shift F.T).Right x) := by
      intro x hx
      induction hx with
      | refl =>
        refine ⟨TightSetup.FsLift.right_of_sep_eq Λ Λ₁ hg'Λ ?_, fun h' => by omega⟩
        rw [hsame₁ _ (by rw [hBu₁, hg'row]; omega) (by rw [hBv₁, hg'row]; omega)]
      | @tail x y _ hxy ih =>
        refine ⟨Λ₁.right_closed hS₁ htr₁ (F.fs_cross m₁ S₁) ih.1 hxy, fun hy => ?_⟩
        by_cases hxr : F.setup.gRow x ≤ t
        · exact (Λ₂'.shift F.T).right_closed hS₂ htr₂ (F.fs_cross m₂ S₂) (ih.2 hxr) hxy
        · have hr := F.setup.gArc_row hxy
          exact TightSetup.FsLift.junction Λ₁ (Λ₂'.shift F.T) (Λ.shift F.T) hS₁ hS₂ hSs htr₁ htr₂ htr F.fs_cross t hac
            hac'.1 hac'.2 hbc hbc'.1 hbc'.2 ih.1 (by omega) (by omega) hxy
    have hh₂' : (Λ₂'.shift F.T).Right h := (hP h hg'h).2 (by omega)
    have hh₂ := (TightSetup.FsLift.right_shift Λ₂' F.T h).1 hh₂'
    refine hfin (TightSetup.FsLift.right_of_sep_shift Λ₂' Λ F.T hh₂ ?_)
    rw [hrowT h]
    exact hshift₂ (j - σ) (by rw [hBu₂]; omega) (by rw [hBv₂]; omega)
theorem shortArc (hH : ¬ G.IsHamiltonian) : F.coverRowGraph.ShortArc :=
  fun _ hR _ _ hg hgh => ⟨fun hl => F.fs_shortT hH hR hg hgh hl,
    fun hl => F.fs_short2T hH hR hg hgh hl⟩
end FiveData
end GNW.CMap.TorusCoords
end

open GNW CMap CMap.TorusCoords SimpleGraph

theorem OMA.solution : OMA.R_wp_grunbaum_nash_williams_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _ ρ τ F h
  exact F.shortArc h
