import OMAReductions.R_wp_grunbaum_nash_williams_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
基于 Qiyuan Gu 的 Grünbaum–Nash-Williams 形式证明。
-- Source: https://github.com/fireflySentinel-experiments/wp-open-math-problem-llm-experiment/tree/e82b1d1a946eb6dc9b2e9f09ea427e180d38e438/grunbaum-nash-williams/lean
-- Source: https://github.com/lefttosolve2/open-math-agents/tree/2b50d9c72ac9542b4c96b67cf435c977102487cc/reductions
-- Credit: @Folqr (statement), @laurilehtinen (Lean 4.33.1 port in R2).
Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
R1 重新组织依赖，沿几何论证拆分证明。从水平圈构造不交配对，沿圆柱粘合。
-/

-- === MOD 267: GNW.TorusSixNC ===
section
namespace GNW
namespace Disc
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {K : Disc M}
theorem IsLinkage.nonCrossing {P : Pairing K.n} {F : Finset D} (hF : K.IsLinkage P F) :
    P.NonCrossing := by
  intro i j hij hjπ hπ
  set L := linkageOf K.compat_toPDisc hF
  have hd := L.disj i j (ne_of_gt hij) (ne_of_lt hjπ)
  exact K.toPDisc.crossing hij hjπ hπ (L.isPath i) (L.isPath j) (L.avoid i) (L.avoid j) hd
end Disc
end GNW
end

-- === MOD 268: GNW.TorusSixDiscDefs ===
section
open Equiv Function Fin.NatCast
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
namespace CylDisc
variable {CA : CylArc S} (CD : CylDisc CA)
public structure Layout where
  j₀ : Fin (CD.m' + 1)
  dir : Fin (CD.m' + 1)
  dir_pm : dir = 1 ∨ dir = -1
  nR : ℕ
  arc_hi : ∀ t : ℕ, t ≤ CA.m → CD.c (-(j₀ + (t : Fin (CD.m' + 1)) * dir)) = CA.arc.outC t
  arc_lo : ∀ t : ℕ, t ≤ CA.m →
    CD.c (-(j₀ + ((CA.m + 1 + nR + t : ℕ) : Fin (CD.m' + 1)) * dir)) = CA.arc.inC ((CA.m - t : ℕ) : Fin (CA.m + 1))
  side_R : ∀ t : ℕ, CA.m < t → t ≤ CA.m + nR →
    ∃ i, CD.c (-(j₀ + (t : Fin (CD.m' + 1)) * dir)) = S.inC i
  side_L : ∀ t : ℕ, 2 * CA.m + 1 + nR < t → t < CD.m' + 1 →
    ∃ i, CD.c (-(j₀ + (t : Fin (CD.m' + 1)) * dir)) = S.outC i
  size : 2 * CA.m + 2 + nR ≤ CD.m' + 1
public noncomputable def qSign (Q : Finset D) (j : Fin (CD.m' + 1)) : ℤ := by
  classical
  exact (if ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j)) then 1 else 0) -
    (if ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j)) then 1 else 0)
end CylDisc
end GNW.CMap
end

-- === MOD 269: GNW.TorusSixDiscLinkBase ===
section
open Equiv Function Fin.NatCast
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
namespace TorusCoords
theorem posCross_local {Q : Finset D} (hQ : M.IsFamily Q) (hpos : PosCross S Q) (i : Fin (n + 1)) :
    (∃ d ∈ Q, d ∈ S.sector i) ∧ (∀ d ∈ Q, M.vert d = S.vertex i → d ∈ S.sector i) ∧
      ∀ e ∈ Q, M.head e = S.vertex i → M.α e ∉ S.sector i := by
  classical
  set a : ℕ := ((S.sector i).filter (· ∈ Q)).card with ha
  set b : ℕ := ((S.sector i).filter (fun d => M.α d ∈ Q)).card with hb
  have hflow : ∑ d ∈ S.sector i, M.flow Q d = (a : ℤ) - b := by
    simp only [CMap.flow, Finset.sum_sub_distrib, Finset.sum_boole, ha, hb]
  have ha1 : a ≤ 1 := by
    refine le_trans (Finset.card_le_card ?_) (hQ.out_le (S.vertex i))
    intro d hd
    rw [Finset.mem_filter] at hd ⊢
    exact ⟨hd.2, VFCurve.mem_sector_vert hd.1⟩
  have h1 := hpos i
  rw [hflow] at h1
  have hai : a = 1 := by omega
  have hbi : b = 0 := by omega
  obtain ⟨d0, hd0⟩ : ((S.sector i).filter (· ∈ Q)).Nonempty := by
    rw [← Finset.card_pos]; omega
  rw [Finset.mem_filter] at hd0
  refine ⟨⟨d0, hd0.2, hd0.1⟩, fun d hd hdv => ?_, fun e he hev hαe => ?_⟩
  · have : d = d0 := hQ.out_unique hd hd0.2 (hdv.trans (VFCurve.mem_sector_vert hd0.1).symm)
    rw [this]; exact hd0.1
  · have : M.α e ∈ (S.sector i).filter (fun d => M.α d ∈ Q) := by
      rw [Finset.mem_filter]; exact ⟨hαe, by rw [M.α_α]; exact he⟩
    have hb0 : 0 < b := Finset.card_pos.2 ⟨_, this⟩
    omega
theorem posCross_in {Q : Finset D} (hQ : M.IsFamily Q) (hpos : PosCross S Q) (i : Fin (n + 1)) :
    ∃ e ∈ Q, M.head e = S.vertex i := by
  obtain ⟨d, hd, hds⟩ := (posCross_local hQ hpos i).1
  exact (hQ.exists_head_iff (S.vertex i)).2 ⟨d, hd, VFCurve.mem_sector_vert hds⟩
end TorusCoords
private lemma sdl_M_vert_S (i : Fin (n + 1)) {x : D} (hx : x = S.inC i ∨ x = S.outC i) :
    M.vert x = S.vertex i := by
  rcases hx with rfl | rfl
  · rfl
  · exact VFCurve.vert_outC S i
private lemma sdl_cut_vert_inC_ne_outC (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.vert (S.inC i) ≠ S.cut.vert (S.outC i) := fun h =>
  VFCurve.inC_not_mem_sector (S := S) i ((VFCurve.cut_vert_eq_outC_iff hS i _).1 h)
private lemma sdl_S_corner_eq (hS : S.IsSimple) {i : Fin (n + 1)} {x y : D}
    (hx : x = S.inC i ∨ x = S.outC i) (hy : y = S.inC i ∨ y = S.outC i)
    (h : S.cut.vert x = S.cut.vert y) : x = y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rfl
  · exact absurd h (sdl_cut_vert_inC_ne_outC hS i)
  · exact absurd h.symm (sdl_cut_vert_inC_ne_outC hS i)
  · rfl
namespace CylArc
variable (CA : CylArc S)
theorem sdl_cut_vert_of_disc {y y' : D} (h : CA.disc.vert y = CA.disc.vert y') :
    S.cut.vert y = S.cut.vert y' := by
  rw [CMap.vert_eq_iff] at h ⊢
  exact S.cut.sameCycle_of_splitCorners CA.arc.pairs (VFArc.pairsAtVertices CA.arc) h
theorem sdl_M_vert_outC (k : Fin (CA.m + 1)) :
    M.vert (CA.arc.outC k) = M.vert (CA.arc.inC k) :=
  VFCurve.vert_eq_of_cut_vert_eq (S := S) (d' := CA.arc.inC k) (CA.arc.vert_outC k)
theorem sdl_S_corner_arc (hS : S.IsSimple) {i : Fin (n + 1)} {k : Fin (CA.m + 1)} {x : D}
    (hxS : x = S.inC i ∨ x = S.outC i) (hxk : S.cut.vert x = CA.arc.vertex k) : CA.IsArcC x := by
  have hMv : M.vert (CA.arc.inC k) = S.vertex i :=
    (VFCurve.vert_eq_of_cut_vert_eq (S := S) (d' := CA.arc.inC k) hxk).symm.trans
      (sdl_M_vert_S i hxS)
  have hk : k.val = 0 ∨ k.val = CA.m := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨hc1, hc2⟩ := hcon
    exact CA.inner k (Nat.pos_of_ne_zero hc1) (by have := k.isLt; omega) i hMv
  rcases hk with hk | hk
  · have hk0 : k = 0 := Fin.ext (by simp [hk])
    subst hk0
    rcases CA.start i hMv with h1 | h1 | ⟨hm0, h1 | h1⟩
    · exact ⟨0, Or.inl (sdl_S_corner_eq hS hxS (Or.inl h1) hxk)⟩
    · exact ⟨0, Or.inl (sdl_S_corner_eq hS hxS (Or.inr h1) hxk)⟩
    · have hl : Fin.last CA.m = 0 := Fin.ext (by simp [hm0])
      have e : CA.arc.vertex 0 = S.cut.vert (CA.arc.outC (Fin.last CA.m)) := by
        rw [CA.arc.vert_outC, hl]
      exact ⟨Fin.last CA.m, Or.inr (sdl_S_corner_eq hS hxS (Or.inl h1) (hxk.trans e))⟩
    · have hl : Fin.last CA.m = 0 := Fin.ext (by simp [hm0])
      have e : CA.arc.vertex 0 = S.cut.vert (CA.arc.outC (Fin.last CA.m)) := by
        rw [CA.arc.vert_outC, hl]
      exact ⟨Fin.last CA.m, Or.inr (sdl_S_corner_eq hS hxS (Or.inr h1) (hxk.trans e))⟩
  · have hkl : k = Fin.last CA.m := Fin.ext (by simp [hk])
    subst hkl
    have hMv' : M.vert (CA.arc.outC (Fin.last CA.m)) = S.vertex i :=
      (CA.sdl_M_vert_outC _).trans hMv
    have e0 : S.cut.vert x = S.cut.vert (CA.arc.outC (Fin.last CA.m)) :=
      hxk.trans (CA.arc.vert_outC _).symm
    rcases CA.stop i hMv' with h1 | h1 | ⟨hm0, h1 | h1⟩
    · exact ⟨Fin.last CA.m, Or.inr (sdl_S_corner_eq hS hxS (Or.inl h1) e0)⟩
    · exact ⟨Fin.last CA.m, Or.inr (sdl_S_corner_eq hS hxS (Or.inr h1) e0)⟩
    · have hl : Fin.last CA.m = 0 := Fin.ext (by simp [hm0])
      have e : CA.arc.vertex (Fin.last CA.m) = CA.arc.vertex 0 := by rw [hl]
      exact ⟨0, Or.inl (sdl_S_corner_eq hS hxS (Or.inl h1) (hxk.trans e))⟩
    · have hl : Fin.last CA.m = 0 := Fin.ext (by simp [hm0])
      have e : CA.arc.vertex (Fin.last CA.m) = CA.arc.vertex 0 := by rw [hl]
      exact ⟨0, Or.inl (sdl_S_corner_eq hS hxS (Or.inr h1) (hxk.trans e))⟩
end CylArc
end GNW.CMap
end

-- === MOD 270: GNW.TorusSixDiscLinkSign ===
section
open Equiv Function Fin.NatCast
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
namespace CylDisc
theorem qsg_pos_inj {N : ℕ} {j₀ dir : Fin (N + 1)} (hd : dir = 1 ∨ dir = -1) {t t' : ℕ}
    (ht : t < N + 1) (ht' : t' < N + 1)
    (h : j₀ + (t : Fin (N + 1)) * dir = j₀ + (t' : Fin (N + 1)) * dir) : t = t' := by
  have h1 := add_left_cancel h
  have h2 : (t : Fin (N + 1)) = (t' : Fin (N + 1)) := by
    rcases hd with rfl | rfl
    · simpa using h1
    · have h3 : -(t : Fin (N + 1)) = -(t' : Fin (N + 1)) := by
        rw [← mul_neg_one, ← mul_neg_one (t' : Fin (N + 1))]; exact h1
      exact neg_injective h3
  have h3 := congrArg Fin.val h2
  rwa [Fin.val_cast_of_lt ht, Fin.val_cast_of_lt ht'] at h3
variable {CA : CylArc S} (CD : CylDisc CA)
theorem qsg_val_one_zero {Q : Finset D} {j : Fin (CD.m' + 1)}
    (h1 : ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j)))
    (h2 : ¬ ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j))) :
    CD.qSign Q j = 1 := by
  unfold qSign
  rw [if_pos h1, if_neg h2]
  norm_num
theorem qsg_val_zero_one {Q : Finset D} {j : Fin (CD.m' + 1)}
    (h1 : ¬ ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j)))
    (h2 : ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j))) :
    CD.qSign Q j = -1 := by
  unfold qSign
  rw [if_neg h1, if_pos h2]
  norm_num
theorem qsg_val_ge {Q : Finset D} {j : Fin (CD.m' + 1)}
    (h2 : ¬ ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j))) :
    CD.qSign Q j = 1 ∨ CD.qSign Q j = 0 := by
  unfold qSign
  rw [if_neg h2]
  by_cases h1 : ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j))
  · rw [if_pos h1]; norm_num
  · rw [if_neg h1]; norm_num
theorem qsg_val_le {Q : Finset D} {j : Fin (CD.m' + 1)}
    (h1 : ¬ ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j))) :
    CD.qSign Q j = -1 ∨ CD.qSign Q j = 0 := by
  unfold qSign
  rw [if_neg h1]
  by_cases h2 : ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j))
  · rw [if_pos h2]; norm_num
  · rw [if_neg h2]; norm_num
theorem qsg_pos_eq (L : CD.Layout) {t t' : ℕ} (ht : t < CD.m' + 1) (ht' : t' < CD.m' + 1)
    (h : CD.c (-(L.j₀ + (t : Fin (CD.m' + 1)) * L.dir)) =
      CD.c (-(L.j₀ + (t' : Fin (CD.m' + 1)) * L.dir))) : t = t' :=
  qsg_pos_inj L.dir_pm ht ht' (neg_injective (CA.disc.injective_of_vert_comp CD.hcv h))
theorem qsg_S_not_arc (hS : S.IsSimple) (L : CD.Layout) {t : ℕ} (ht : t < CD.m' + 1)
    (h1 : CA.m < t) (h2 : ∀ s, s ≤ CA.m → t ≠ CA.m + 1 + L.nR + s) {i : Fin (n + 1)} {x : D}
    (hxS : x = S.inC i ∨ x = S.outC i) (hx : CD.c (-(L.j₀ + (t : Fin (CD.m' + 1)) * L.dir)) = x) :
    ∀ k, S.cut.vert x ≠ CA.arc.vertex k := by
  intro k hk
  obtain ⟨k', hk'⟩ := CA.sdl_S_corner_arc hS hxS hk
  have hsz := L.size
  have hk'm : k'.val ≤ CA.m := Nat.lt_succ_iff.1 k'.isLt
  have hk'' : ((k'.val : ℕ) : Fin (CA.m + 1)) = k' := Fin.ext (Fin.val_cast_of_lt k'.isLt)
  rcases hk' with h | h
  · have hlo := L.arc_lo (CA.m - k'.val) (Nat.sub_le _ _)
    have e1 : CA.m - (CA.m - k'.val) = k'.val := by omega
    rw [e1, hk''] at hlo
    have := CD.qsg_pos_eq L (by omega) ht (hlo.trans (h.symm.trans hx.symm))
    exact h2 (CA.m - k'.val) (Nat.sub_le _ _) this.symm
  · have hhi := L.arc_hi k'.val hk'm
    rw [hk''] at hhi
    have := CD.qsg_pos_eq L (by omega) ht (hhi.trans (h.symm.trans hx.symm))
    omega
theorem qsg_inC_first_not (hS : S.IsSimple) {Q : Finset D} (hQ : M.IsFamily Q)
    {k : Fin (CA.m + 1)} (hu : CA.QUp Q k) {j : Fin (CD.m' + 1)} (hx : CD.c (-j) = CA.arc.inC k) :
    ¬ ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j)) := by
  rw [hx]
  rintro ⟨d, hd, hdv⟩
  rw [CA.disc_vert_eq_inC_iff hS k d] at hdv
  obtain ⟨⟨o, ho, hos⟩, -⟩ := hu
  have hov : M.vert o = M.vert (CA.arc.inC k) :=
    VFCurve.vert_eq_of_cut_vert_eq (S := S) (CMap.vert_of_mem_sectorOf S.cut hos)
  have hdv' : M.vert d = M.vert (CA.arc.inC k) :=
    VFCurve.vert_eq_of_cut_vert_eq (S := S) (d' := CA.arc.inC k) hdv.1
  have hdo : d = o := hQ.out_unique hd ho (hdv'.trans hov.symm)
  exact hdv.2 (by rw [hdo]; exact hos)
theorem qsg_inC_second_not (hS : S.IsSimple) {Q : Finset D} (hQ : M.IsFamily Q)
    {k : Fin (CA.m + 1)} (hdn : CA.QDown Q k) {j : Fin (CD.m' + 1)} (hx : CD.c (-j) = CA.arc.inC k) :
    ¬ ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j)) := by
  rw [hx]
  rintro ⟨e, he, hev⟩
  rw [CA.disc_vert_eq_inC_iff hS k _] at hev
  obtain ⟨-, ⟨e0, he0, he0s⟩⟩ := hdn
  have h0 : M.vert (M.α e0) = M.vert (CA.arc.inC k) :=
    VFCurve.vert_eq_of_cut_vert_eq (S := S) (CMap.vert_of_mem_sectorOf S.cut he0s)
  have h1 : M.vert (M.α e) = M.vert (CA.arc.inC k) :=
    VFCurve.vert_eq_of_cut_vert_eq (S := S) (d' := CA.arc.inC k) hev.1
  have hee : e = e0 :=
    hQ.in_unique he he0 (show M.vert (M.α e) = M.vert (M.α e0) from h1.trans h0.symm)
  exact hev.2 (by rw [hee]; exact he0s)
theorem qsg_inC_first (hS : S.IsSimple) {Q : Finset D} (hQ : M.IsFamily Q)
    {k : Fin (CA.m + 1)} (hdn : CA.QDown Q k) (hin : ∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i)
    {j : Fin (CD.m' + 1)} (hx : CD.c (-j) = CA.arc.inC k) :
    ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j)) := by
  rw [hx]
  obtain ⟨hno, ⟨e0, he0, he0s⟩⟩ := hdn
  have h0 : M.vert (M.α e0) = M.vert (CA.arc.inC k) :=
    VFCurve.vert_eq_of_cut_vert_eq (S := S) (CMap.vert_of_mem_sectorOf S.cut he0s)
  obtain ⟨d, hd, hdv⟩ := (hQ.exists_head_iff (M.head e0)).1 ⟨e0, he0, rfl⟩
  refine ⟨d, hd, (CA.disc_vert_eq_inC_iff hS k d).2 ⟨?_, hno d hd⟩⟩
  have h2 : M.vert d = M.vert (CA.arc.inC k) := hdv.trans h0
  exact ((VFCurve.cut_vert_eq_iff_of_not hin d).2 h2.symm).symm
theorem qsg_inC_second (hS : S.IsSimple) {Q : Finset D} (hQ : M.IsFamily Q)
    {k : Fin (CA.m + 1)} (hu : CA.QUp Q k) (hin : ∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i)
    {j : Fin (CD.m' + 1)} (hx : CD.c (-j) = CA.arc.inC k) :
    ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j)) := by
  rw [hx]
  obtain ⟨⟨o, ho, hos⟩, hno⟩ := hu
  have h0 : M.vert o = M.vert (CA.arc.inC k) :=
    VFCurve.vert_eq_of_cut_vert_eq (S := S) (CMap.vert_of_mem_sectorOf S.cut hos)
  obtain ⟨e, he, hev⟩ := (hQ.exists_head_iff (M.vert o)).2 ⟨o, ho, rfl⟩
  refine ⟨e, he, (CA.disc_vert_eq_inC_iff hS k _).2 ⟨?_, hno e he⟩⟩
  have h2 : M.vert (M.α e) = M.vert (CA.arc.inC k) := hev.trans h0
  exact ((VFCurve.cut_vert_eq_iff_of_not hin _).2 h2.symm).symm
open GNW.CMap.TorusCoords in
theorem qSign_layout' (hS : S.IsSimple) (hL0 : CA.bL = S.hOut) {Q : Finset D} (hQ : M.IsFamily Q)
    (hpos : PosCross S Q) {p : ℕ} (hpm : p < CA.m) (hup : ∀ k : Fin (CA.m + 1), k.val ≤ p → CA.QUp Q k)
    (hdown : ∀ k : Fin (CA.m + 1), p < k.val → CA.QDown Q k) (L : CD.Layout) :
    (∀ t : ℕ, t ≤ p → CD.qSign Q (L.j₀ + (t : Fin (CD.m' + 1)) * L.dir) = 1) ∧
    (∀ t : ℕ, p < t → t ≤ CA.m → CD.qSign Q (L.j₀ + (t : Fin (CD.m' + 1)) * L.dir) = -1) ∧
    (∀ t : ℕ, CA.m < t → t ≤ CA.m + L.nR → CD.qSign Q (L.j₀ + (t : Fin (CD.m' + 1)) * L.dir) = -1) ∧
    (CD.qSign Q (L.j₀ + ((CA.m + 1 + L.nR : ℕ) : Fin (CD.m' + 1)) * L.dir) = 1 ∨
      CD.qSign Q (L.j₀ + ((CA.m + 1 + L.nR : ℕ) : Fin (CD.m' + 1)) * L.dir) = 0) ∧
    (∀ t : ℕ, 0 < t → t < CA.m - p →
      CD.qSign Q (L.j₀ + ((CA.m + 1 + L.nR + t : ℕ) : Fin (CD.m' + 1)) * L.dir) = 1) ∧
    (∀ t : ℕ, CA.m - p ≤ t → t < CA.m →
      CD.qSign Q (L.j₀ + ((CA.m + 1 + L.nR + t : ℕ) : Fin (CD.m' + 1)) * L.dir) = -1) ∧
    (CD.qSign Q (L.j₀ + ((2 * CA.m + 1 + L.nR : ℕ) : Fin (CD.m' + 1)) * L.dir) = -1 ∨
      CD.qSign Q (L.j₀ + ((2 * CA.m + 1 + L.nR : ℕ) : Fin (CD.m' + 1)) * L.dir) = 0) ∧
    (∀ t : ℕ, 2 * CA.m + 1 + L.nR < t → t < CD.m' + 1 →
      CD.qSign Q (L.j₀ + (t : Fin (CD.m' + 1)) * L.dir) = 1) := by
  have hsz := L.size
  refine ⟨fun t ht => ?_, fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_, ?_, fun t ht1 ht2 => ?_,
    fun t ht1 ht2 => ?_, ?_, fun t ht1 ht2 => ?_⟩
  ·
    have hc := L.arc_hi t (by omega)
    have hk : ((t : Fin (CA.m + 1))).val = t := Fin.val_cast_of_lt (by omega)
    obtain ⟨⟨o, ho, hos⟩, hno⟩ := hup (t : Fin (CA.m + 1)) (by rw [hk]; exact ht)
    refine CD.qsg_val_one_zero ⟨o, ho, ?_⟩ ?_
    · rw [hc]; exact (CA.disc_vert_eq_outC_iff hS _ o).2 hos
    · rintro ⟨e, he, hev⟩
      rw [hc] at hev
      exact hno e he ((CA.disc_vert_eq_outC_iff hS _ _).1 hev)
  ·
    have hc := L.arc_hi t ht2
    have hk : ((t : Fin (CA.m + 1))).val = t := Fin.val_cast_of_lt (by omega)
    obtain ⟨hno, ⟨e, he, hes⟩⟩ := hdown (t : Fin (CA.m + 1)) (by rw [hk]; exact ht1)
    refine CD.qsg_val_zero_one ?_ ⟨e, he, ?_⟩
    · rintro ⟨d, hd, hdv⟩
      rw [hc] at hdv
      exact hno d hd ((CA.disc_vert_eq_outC_iff hS _ _).1 hdv)
    · rw [hc]; exact (CA.disc_vert_eq_outC_iff hS _ _).2 hes
  ·
    obtain ⟨i, hi⟩ := L.side_R t ht1 ht2
    have hnot := CD.qsg_S_not_arc hS L (by omega) ht1 (fun s _ => by omega) (Or.inl rfl) hi
    have hiff : ∀ d, CA.disc.vert d = CA.disc.vert (S.inC i) ↔
        M.vert d = S.vertex i ∧ d ∉ S.sector i := by
      intro d
      have h1 := CA.disc_vert_eq_iff_of_not hS hnot d
      have h2 := VFCurve.cut_vert_eq_inC_iff hS i d
      constructor
      · intro h; exact h2.1 (h1.1 h.symm).symm
      · intro h; exact (h1.2 (h2.2 h).symm).symm
    have hl := posCross_local hQ hpos i
    refine CD.qsg_val_zero_one ?_ ?_
    · rintro ⟨d, hd, hdv⟩
      rw [hi, hiff] at hdv
      exact hdv.2 (hl.2.1 d hd hdv.1)
    · obtain ⟨e, he, hev⟩ := posCross_in hQ hpos i
      exact ⟨e, he, by rw [hi, hiff]; exact ⟨hev, hl.2.2 e he hev⟩⟩
  ·
    have hc : CD.c (-(L.j₀ + ((CA.m + 1 + L.nR : ℕ) : Fin (CD.m' + 1)) * L.dir)) =
        CA.arc.inC ((CA.m : ℕ) : Fin (CA.m + 1)) := L.arc_lo 0 (Nat.zero_le _)
    have hk : ((CA.m : ℕ) : Fin (CA.m + 1)).val = CA.m := Fin.val_cast_of_lt (Nat.lt_succ_self _)
    have hdn := hdown ((CA.m : ℕ) : Fin (CA.m + 1)) (by rw [hk]; exact hpm)
    exact CD.qsg_val_ge (CD.qsg_inC_second_not hS hQ hdn hc)
  ·
    have hc := L.arc_lo t (by omega)
    have hk : ((CA.m - t : ℕ) : Fin (CA.m + 1)).val = CA.m - t := Fin.val_cast_of_lt (by omega)
    have hdn := hdown ((CA.m - t : ℕ) : Fin (CA.m + 1)) (by rw [hk]; omega)
    have hin := CA.inner ((CA.m - t : ℕ) : Fin (CA.m + 1)) (by rw [hk]; omega) (by rw [hk]; omega)
    exact CD.qsg_val_one_zero (CD.qsg_inC_first hS hQ hdn hin hc)
      (CD.qsg_inC_second_not hS hQ hdn hc)
  ·
    have hc := L.arc_lo t (by omega)
    have hk : ((CA.m - t : ℕ) : Fin (CA.m + 1)).val = CA.m - t := Fin.val_cast_of_lt (by omega)
    have hu := hup ((CA.m - t : ℕ) : Fin (CA.m + 1)) (by rw [hk]; omega)
    have hin := CA.inner ((CA.m - t : ℕ) : Fin (CA.m + 1)) (by rw [hk]; omega) (by rw [hk]; omega)
    exact CD.qsg_val_zero_one (CD.qsg_inC_first_not hS hQ hu hc)
      (CD.qsg_inC_second hS hQ hu hin hc)
  ·
    have e1 : CA.m + 1 + L.nR + CA.m = 2 * CA.m + 1 + L.nR := by omega
    have hc : CD.c (-(L.j₀ + ((2 * CA.m + 1 + L.nR : ℕ) : Fin (CD.m' + 1)) * L.dir)) =
        CA.arc.inC ((0 : ℕ) : Fin (CA.m + 1)) := by
      have h := L.arc_lo CA.m le_rfl
      rw [e1, Nat.sub_self] at h
      exact h
    have hk : ((0 : ℕ) : Fin (CA.m + 1)).val = 0 := Fin.val_cast_of_lt (Nat.succ_pos _)
    have hu := hup ((0 : ℕ) : Fin (CA.m + 1)) (by rw [hk]; exact Nat.zero_le _)
    exact CD.qsg_val_le (CD.qsg_inC_first_not hS hQ hu hc)
  ·
    obtain ⟨i, hi⟩ := L.side_L t ht1 ht2
    have hnot := CD.qsg_S_not_arc hS L ht2 (by omega) (fun s _ => by omega) (Or.inr rfl) hi
    have hiff : ∀ d, CA.disc.vert d = CA.disc.vert (S.outC i) ↔ d ∈ S.sector i := by
      intro d
      have h1 := CA.disc_vert_eq_iff_of_not hS hnot d
      have h2 := VFCurve.cut_vert_eq_outC_iff hS i d
      constructor
      · intro h; exact h2.1 (h1.1 h.symm).symm
      · intro h; exact (h1.2 (h2.2 h).symm).symm
    have hl := posCross_local hQ hpos i
    refine CD.qsg_val_one_zero ?_ ?_
    · obtain ⟨d, hd, hds⟩ := hl.1
      exact ⟨d, hd, by rw [hi, hiff]; exact hds⟩
    · rintro ⟨e, he, hev⟩
      rw [hi, hiff] at hev
      exact hl.2.2 e he (VFCurve.mem_sector_vert hev) hev
end CylDisc
end GNW.CMap
end

-- === MOD 271: GNW.TorusSixDiscLinkPeak ===
section
open Equiv Function Fin.NatCast
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
namespace CylDisc
open GNW.CMap.TorusCoords in
private lemma pk_posCross_local {Q : Finset D} (hQ : M.IsFamily Q) (hpos : PosCross S Q)
    (i : Fin (n + 1)) :
    (∀ d ∈ Q, M.vert d = S.vertex i → d ∈ S.sector i) ∧
      ∀ e ∈ Q, M.head e = S.vertex i → M.α e ∉ S.sector i := by
  classical
  set a : ℕ := ((S.sector i).filter (· ∈ Q)).card with ha
  set b : ℕ := ((S.sector i).filter (fun d => M.α d ∈ Q)).card with hb
  have hflow : ∑ d ∈ S.sector i, M.flow Q d = (a : ℤ) - b := by
    simp only [CMap.flow, Finset.sum_sub_distrib, Finset.sum_boole, ha, hb]
  have ha1 : a ≤ 1 := by
    refine le_trans (Finset.card_le_card ?_) (hQ.out_le (S.vertex i))
    intro d hd
    rw [Finset.mem_filter] at hd ⊢
    exact ⟨hd.2, VFCurve.mem_sector_vert hd.1⟩
  have h1 := hpos i
  rw [hflow] at h1
  have hai : a = 1 := by omega
  obtain ⟨d0, hd0⟩ : ((S.sector i).filter (· ∈ Q)).Nonempty := by
    rw [← Finset.card_pos]; omega
  rw [Finset.mem_filter] at hd0
  refine ⟨fun d hd hdv => ?_, fun e he hev hαe => ?_⟩
  · have : d = d0 := hQ.out_unique hd hd0.2 (hdv.trans (VFCurve.mem_sector_vert hd0.1).symm)
    rw [this]; exact hd0.1
  · have : M.α e ∈ (S.sector i).filter (fun d => M.α d ∈ Q) := by
      rw [Finset.mem_filter]; exact ⟨hαe, by rw [M.α_α]; exact he⟩
    have hb0 : 0 < b := Finset.card_pos.2 ⟨_, this⟩
    omega
private lemma pk_cut_vert_of_disc {CA : CylArc S} {y y' : D}
    (h : CA.disc.vert y = CA.disc.vert y') : S.cut.vert y = S.cut.vert y' := by
  rw [CMap.vert_eq_iff] at h ⊢
  exact S.cut.sameCycle_of_splitCorners CA.arc.pairs (VFArc.pairsAtVertices CA.arc) h
private lemma pk_cut_same {CA : CylArc S} {k : Fin (CA.m + 1)} {x y : D}
    (hx : CA.disc.vert x = CA.disc.vert (CA.arc.outC k))
    (hy : CA.disc.vert y = CA.disc.vert (CA.arc.inC k)) : S.cut.vert x = S.cut.vert y :=
  (pk_cut_vert_of_disc hx).trans ((CA.arc.vert_outC k).trans (pk_cut_vert_of_disc hy).symm)
private lemma pk_excl (hS : S.IsSimple) {CA : CylArc S} {Q : Finset D} (hQ : M.IsFamily Q)
    {k : Fin (CA.m + 1)} {x y : D} (hxQ : x ∈ Q) (hyQ : y ∈ Q)
    (hx : CA.disc.vert x = CA.disc.vert (CA.arc.outC k))
    (hy : CA.disc.vert y = CA.disc.vert (CA.arc.inC k)) : False := by
  have hxy : x = y :=
    hQ.out_unique hxQ hyQ (VFCurve.vert_eq_of_cut_vert_eq (pk_cut_same hx hy))
  subst hxy
  have h1 : CA.arc.inC k ∈ CA.sector k := (CA.disc_vert_eq_outC_iff hS k _).1 (hy.symm.trans hx)
  exact ((CA.disc_vert_eq_inC_iff hS k _).1 rfl).2 h1
open GNW.CMap.TorusCoords in
private lemma pk_S_contra (hS : S.IsSimple) {Q : Finset D} (hQ : M.IsFamily Q)
    (hpos : PosCross S Q) {i : Fin (n + 1)} {x e : D} (hxQ : x ∈ Q) (heQ : e ∈ Q)
    (hfe : M.famNext Q e = x) (hxi : M.vert x = S.vertex i)
    (hz : S.cut.vert x = S.cut.vert (M.α e)) : False := by
  have hloc := pk_posCross_local hQ hpos i
  have hxs : x ∈ S.sector i := hloc.1 x hxQ hxi
  have hhe : M.head e = S.vertex i := by rw [← hQ.vert_famNext heQ, hfe, hxi]
  have hes : M.α e ∉ S.sector i := hloc.2 e heQ hhe
  exact hes ((VFCurve.cut_vert_eq_outC_iff hS i _).1
    (hz.symm.trans ((VFCurve.cut_vert_eq_outC_iff hS i x).2 hxs)))
open GNW.CMap.TorusCoords in
private lemma pk_core (hS : S.IsSimple) {CA : CylArc S} {Q : Finset D} (hQ : M.IsFamily Q)
    (hQ1 : M.famCycles Q = {Q}) (hQS : ∃ d ∈ Q, ∃ i, M.vert d = S.vertex i)
    (hpos : PosCross S Q) {d1 d2 : D} (hd1 : d1 ∈ Q) (hd2 : d2 ∈ Q) {ℓ1 ℓ2 : ℕ}
    (h1 : ∀ i < ℓ1, ¬ CA.Split (M.α ((M.famNext Q)^[i] d1)))
    (h2 : ∀ i < ℓ2, ¬ CA.Split (M.α ((M.famNext Q)^[i] d2)))
    (hn1 : M.famNext Q ((M.famNext Q)^[ℓ1] d1) = d2)
    (hn2 : M.famNext Q ((M.famNext Q)^[ℓ2] d2) = d1)
    (hz1 : S.cut.vert d1 = S.cut.vert (M.α ((M.famNext Q)^[ℓ2] d2)))
    (hz2 : S.cut.vert d2 = S.cut.vert (M.α ((M.famNext Q)^[ℓ1] d1))) : False := by
  have hns : ∀ {x : D}, x ∈ Q → ∀ {ℓ : ℕ}, (∀ i < ℓ, ¬ CA.Split (M.α ((M.famNext Q)^[i] x))) →
      ∀ i < ℓ, ¬ CA.Split ((M.famNext Q)^[i + 1] x) := by
    intro x hx ℓ hℓ i hi hs
    apply hℓ i hi
    rw [Function.iterate_succ_apply'] at hs
    exact (CA.split_iff_of_vert_eq (show M.vert (M.famNext Q ((M.famNext Q)^[i] x)) =
      M.vert (M.α ((M.famNext Q)^[i] x)) from hQ.vert_famNext (hQ.famNext_iterate_mem hx i))).1 hs
  have hd2' : (M.famNext Q)^[ℓ1 + 1] d1 = d2 := by rw [Function.iterate_succ_apply', hn1]
  have hd1' : (M.famNext Q)^[ℓ2 + 1] d2 = d1 := by rw [Function.iterate_succ_apply', hn2]
  obtain ⟨N, hN⟩ : ∃ N, N = ℓ2 + 1 + (ℓ1 + 1) := ⟨_, rfl⟩
  have hper : IsPeriodicPt (M.famNext Q) N d1 := by
    show (M.famNext Q)^[N] d1 = d1
    rw [hN, Function.iterate_add_apply, hd2', hd1']
  have hmod : ∀ r, (M.famNext Q)^[r] d1 = (M.famNext Q)^[r % N] d1 := by
    intro r
    conv_lhs => rw [← Nat.mod_add_div r N]
    rw [Function.iterate_add_apply, (hper.mul_const (r / N)).eq]
  obtain ⟨d, hdQ, i, hdi⟩ := hQS
  have hcyc : M.famCycle Q d1 = Q := by
    have : M.famCycle Q d1 ∈ M.famCycles Q := IsFamily.mem_famCycles_iff.2 ⟨d1, hd1, rfl⟩
    rw [hQ1] at this
    exact Finset.mem_singleton.1 this
  have hdc : d ∈ M.famCycle Q d1 := by rw [hcyc]; exact hdQ
  obtain ⟨-, r, hr⟩ := IsFamily.mem_famCycle.1 hdc
  rw [hmod r] at hr
  have hlt : r % N < N := Nat.mod_lt _ (by omega)
  have hsplit : CA.Split ((M.famNext Q)^[r % N] d1) := by rw [hr]; exact Or.inl ⟨i, hdi⟩
  rcases Nat.lt_or_ge (r % N) (ℓ1 + 2) with hs | hs
  · rcases Nat.eq_zero_or_pos (r % N) with h0 | h0
    · rw [h0, Function.iterate_zero_apply] at hr
      subst hr
      exact pk_S_contra hS hQ hpos hd1 (hQ.famNext_iterate_mem hd2 ℓ2) hn2 hdi hz1
    · rcases Nat.lt_or_ge (r % N) (ℓ1 + 1) with h3 | h3
      · obtain ⟨t, ht⟩ : ∃ t, r % N = t + 1 := ⟨r % N - 1, by omega⟩
        rw [ht] at hsplit
        exact hns hd1 h1 t (by omega) hsplit
      · have h4 : r % N = ℓ1 + 1 := by omega
        rw [h4, hd2'] at hr
        subst hr
        exact pk_S_contra hS hQ hpos hd2 (hQ.famNext_iterate_mem hd1 ℓ1) hn1 hdi hz2
  · obtain ⟨t, ht⟩ : ∃ t, r % N = (t + 1) + (ℓ1 + 1) := ⟨r % N - (ℓ1 + 2), by omega⟩
    rw [ht, Function.iterate_add_apply, hd2'] at hsplit
    exact hns hd2 h2 t (by omega) hsplit
open GNW.CMap.TorusCoords in
private lemma pk_finish (hS : S.IsSimple) {CA : CylArc S} {Q : Finset D} (hQ : M.IsFamily Q)
    (hQ1 : M.famCycles Q = {Q}) (hQS : ∃ d ∈ Q, ∃ i, M.vert d = S.vertex i)
    (hpos : PosCross S Q) {k1 k1' k2 k2' : Fin (CA.m + 1)} (hk : k1 = k2 ∨ (k1' = k2 ∧ k2' = k1))
    {d1 d2 : D} (hd1 : d1 ∈ Q) (hd2 : d2 ∈ Q) {ℓ1 ℓ2 : ℕ}
    (h1 : ∀ i < ℓ1, ¬ CA.Split (M.α ((M.famNext Q)^[i] d1)))
    (h2 : ∀ i < ℓ2, ¬ CA.Split (M.α ((M.famNext Q)^[i] d2)))
    (hv1 : CA.disc.vert d1 = CA.disc.vert (CA.arc.outC k1))
    (hw1 : CA.disc.vert (M.α ((M.famNext Q)^[ℓ1] d1)) = CA.disc.vert (CA.arc.outC k1'))
    (hv2 : CA.disc.vert d2 = CA.disc.vert (CA.arc.inC k2))
    (hw2 : CA.disc.vert (M.α ((M.famNext Q)^[ℓ2] d2)) = CA.disc.vert (CA.arc.inC k2')) :
    False := by
  rcases hk with rfl | ⟨rfl, rfl⟩
  · exact pk_excl hS hQ hd1 hd2 hv1 hv2
  · have hz2 : S.cut.vert (M.α ((M.famNext Q)^[ℓ1] d1)) = S.cut.vert d2 := pk_cut_same hw1 hv2
    have hz1 : S.cut.vert d1 = S.cut.vert (M.α ((M.famNext Q)^[ℓ2] d2)) := pk_cut_same hv1 hw2
    have he1 := hQ.famNext_iterate_mem hd1 ℓ1
    have he2 := hQ.famNext_iterate_mem hd2 ℓ2
    have hn1 : M.famNext Q ((M.famNext Q)^[ℓ1] d1) = d2 :=
      hQ.famNext_eq_of he1 hd2 (VFCurve.vert_eq_of_cut_vert_eq hz2).symm
    have hn2 : M.famNext Q ((M.famNext Q)^[ℓ2] d2) = d1 :=
      hQ.famNext_eq_of he2 hd1 (VFCurve.vert_eq_of_cut_vert_eq hz1)
    exact pk_core hS hQ hQ1 hQS hpos hd1 hd2 h1 h2 hn1 hn2 hz1 hz2.symm
variable {CA : CylArc S} (CD : CylDisc CA)
private lemma pk_qSign_cases (Q : Finset D) (j : Fin (CD.m' + 1)) :
    CD.qSign Q j = 1 ∨ CD.qSign Q j = 0 ∨ CD.qSign Q j = -1 := by
  unfold qSign
  split_ifs <;> norm_num
private lemma pk_pair {Q : Finset D} {P : Pairing (CD.m' + 1)}
    (hfix : ∀ j, P.π j = j ↔ CD.qSign Q j = 0)
    (hP : ∀ j, CD.qSign Q j = 1 → ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j)) ∧
        ∃ ℓ : ℕ, (∀ i < ℓ, ¬ CA.Split (M.α ((M.famNext Q)^[i] d))) ∧
          CA.Split (M.α ((M.famNext Q)^[ℓ] d)) ∧
          CA.disc.vert (M.α ((M.famNext Q)^[ℓ] d)) = CA.disc.vert (CD.c (-(P.π j))))
    (hsym : ∀ j, P.π j ≠ j → CD.qSign Q j + CD.qSign Q (P.π j) = 0)
    {j j' : Fin (CD.m' + 1)} (hjj : P.π j = j') (hne : j ≠ j') :
    ∃ x y : Fin (CD.m' + 1), ((x = j ∧ y = j') ∨ (x = j' ∧ y = j)) ∧
      ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-x)) ∧
        ∃ ℓ : ℕ, (∀ i < ℓ, ¬ CA.Split (M.α ((M.famNext Q)^[i] d))) ∧
          CA.disc.vert (M.α ((M.famNext Q)^[ℓ] d)) = CA.disc.vert (CD.c (-y)) := by
  have h0 : CD.qSign Q j ≠ 0 := fun h => hne (((hfix j).2 h).symm.trans hjj)
  have hs := hsym j (by rw [hjj]; exact hne.symm)
  rw [hjj] at hs
  rcases pk_qSign_cases CD Q j with h1 | h1 | h1
  · obtain ⟨d, hd, hdv, ℓ, hℓ, -, hℓv⟩ := hP j h1
    exact ⟨j, j', Or.inl ⟨rfl, rfl⟩, d, hd, hdv, ℓ, hℓ, by rw [hℓv, hjj]⟩
  · exact absurd h1 h0
  · have h2 : CD.qSign Q j' = 1 := by linarith
    have hj' : P.π j' = j := by rw [← hjj, P.invol]
    obtain ⟨d, hd, hdv, ℓ, hℓ, -, hℓv⟩ := hP j' h2
    exact ⟨j', j, Or.inr ⟨rfl, rfl⟩, d, hd, hdv, ℓ, hℓ, by rw [hℓv, hj']⟩
open GNW.CMap.TorusCoords in
theorem peak_not_both' (hS : S.IsSimple) {Q : Finset D} (hQ : M.IsFamily Q)
    (hQ1 : M.famCycles Q = {Q}) (hQS : ∃ d ∈ Q, ∃ i, M.vert d = S.vertex i)
    (hpos : PosCross S Q)
    {P : Pairing (CD.m' + 1)}
    (hfix : ∀ j, P.π j = j ↔ CD.qSign Q j = 0)
    (hP : ∀ j, CD.qSign Q j = 1 → ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j)) ∧
        ∃ ℓ : ℕ, (∀ i < ℓ, ¬ CA.Split (M.α ((M.famNext Q)^[i] d))) ∧
          CA.Split (M.α ((M.famNext Q)^[ℓ] d)) ∧
          CA.disc.vert (M.α ((M.famNext Q)^[ℓ] d)) = CA.disc.vert (CD.c (-(P.π j))))
    (hsym : ∀ j, P.π j ≠ j → CD.qSign Q j + CD.qSign Q (P.π j) = 0)
    {p : ℕ} (hpm : p < CA.m) (L : CD.Layout) :
    ¬ (P.π (L.j₀ + (p : Fin (CD.m' + 1)) * L.dir) = L.j₀ + ((p + 1 : ℕ) : Fin (CD.m' + 1)) * L.dir ∧
      P.π (L.j₀ + ((CA.m + 1 + L.nR + (CA.m - p - 1) : ℕ) : Fin (CD.m' + 1)) * L.dir) =
        L.j₀ + ((CA.m + 1 + L.nR + (CA.m - p) : ℕ) : Fin (CD.m' + 1)) * L.dir) := by
  rintro ⟨hA, hB⟩
  have cA1 := L.arc_hi p hpm.le
  have cA2 := L.arc_hi (p + 1) hpm
  have cB1 := L.arc_lo (CA.m - p - 1) (by omega)
  have cB2 := L.arc_lo (CA.m - p) (by omega)
  rw [show CA.m - (CA.m - p - 1) = p + 1 by omega] at cB1
  rw [show CA.m - (CA.m - p) = p by omega] at cB2
  have hab : ((p : ℕ) : Fin (CA.m + 1)) ≠ ((p + 1 : ℕ) : Fin (CA.m + 1)) := by
    intro h
    have := congrArg Fin.val h
    rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at this
    omega
  have hA12 : L.j₀ + (p : Fin (CD.m' + 1)) * L.dir ≠
      L.j₀ + ((p + 1 : ℕ) : Fin (CD.m' + 1)) * L.dir := by
    intro h
    apply hab
    apply CA.simple.1
    have h2 : CA.arc.outC ((p : ℕ) : Fin (CA.m + 1)) = CA.arc.outC ((p + 1 : ℕ) : Fin (CA.m + 1)) := by
      rw [← cA1, ← cA2, h]
    rw [← CA.arc.vert_outC, ← CA.arc.vert_outC, h2]
  have hB12 : L.j₀ + ((CA.m + 1 + L.nR + (CA.m - p - 1) : ℕ) : Fin (CD.m' + 1)) * L.dir ≠
      L.j₀ + ((CA.m + 1 + L.nR + (CA.m - p) : ℕ) : Fin (CD.m' + 1)) * L.dir := by
    intro h
    apply hab
    apply CA.simple.1
    have h2 : CA.arc.inC ((p + 1 : ℕ) : Fin (CA.m + 1)) = CA.arc.inC ((p : ℕ) : Fin (CA.m + 1)) := by
      rw [← cB1, ← cB2, h]
    show S.cut.vert (CA.arc.inC _) = S.cut.vert (CA.arc.inC _)
    rw [h2]
  obtain ⟨x1, y1, hxy1, d1, hd1, hv1, ℓ1, h1, hw1⟩ := pk_pair CD hfix hP hsym hA hA12
  obtain ⟨x2, y2, hxy2, d2, hd2, hv2, ℓ2, h2, hw2⟩ := pk_pair CD hfix hP hsym hB hB12
  obtain ⟨k1, k1', hk1, hv1', hw1'⟩ : ∃ k1 k1' : Fin (CA.m + 1),
      ((k1 = ((p : ℕ) : Fin (CA.m + 1)) ∧ k1' = ((p + 1 : ℕ) : Fin (CA.m + 1))) ∨
        (k1 = ((p + 1 : ℕ) : Fin (CA.m + 1)) ∧ k1' = ((p : ℕ) : Fin (CA.m + 1)))) ∧
      CA.disc.vert d1 = CA.disc.vert (CA.arc.outC k1) ∧
      CA.disc.vert (M.α ((M.famNext Q)^[ℓ1] d1)) = CA.disc.vert (CA.arc.outC k1') := by
    rcases hxy1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, by rw [hv1, cA1], by rw [hw1, cA2]⟩
    · exact ⟨_, _, Or.inr ⟨rfl, rfl⟩, by rw [hv1, cA2], by rw [hw1, cA1]⟩
  obtain ⟨k2, k2', hk2, hv2', hw2'⟩ : ∃ k2 k2' : Fin (CA.m + 1),
      ((k2 = ((p + 1 : ℕ) : Fin (CA.m + 1)) ∧ k2' = ((p : ℕ) : Fin (CA.m + 1))) ∨
        (k2 = ((p : ℕ) : Fin (CA.m + 1)) ∧ k2' = ((p + 1 : ℕ) : Fin (CA.m + 1)))) ∧
      CA.disc.vert d2 = CA.disc.vert (CA.arc.inC k2) ∧
      CA.disc.vert (M.α ((M.famNext Q)^[ℓ2] d2)) = CA.disc.vert (CA.arc.inC k2') := by
    rcases hxy2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, by rw [hv2, cB1], by rw [hw2, cB2]⟩
    · exact ⟨_, _, Or.inr ⟨rfl, rfl⟩, by rw [hv2, cB2], by rw [hw2, cB1]⟩
  have hk : k1 = k2 ∨ (k1' = k2 ∧ k2' = k1) := by
    rcases hk1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hk2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, rfl⟩
  exact pk_finish hS hQ hQ1 hQS hpos hk hd1 hd2 h1 h2 hv1' hw1' hv2' hw2'
end CylDisc
end GNW.CMap
end

-- === MOD 272: GNW.TorusSixDiscLinkQ ===
section
open Equiv Function Fin.NatCast
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
lemma qlk_freach_symm {E : Type*} [Fintype E] [DecidableEq E] {N : CMap E} {F : Finset E}
    (hF : ∀ x ∈ F, N.α x ∈ F) {u v : N.Vertex} (h : N.FReach F u v) : N.FReach F v u := by
  unfold CMap.FReach at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    obtain ⟨x, hx, h1, h2⟩ := hab
    refine Relation.ReflTransGen.head ⟨N.α x, hF x hx, h2, ?_⟩ ih
    show N.vert (N.α (N.α x)) = _
    rw [N.α_α]
    exact h1
lemma qlk_pairing_of_rel {m : ℕ} (W : Fin m → Fin m → Prop)
    (h2 : ∀ j a b, W j a → W j b → a = b) (h3 : ∀ a b j, W a j → W b j → a = b)
    (hno : ∀ a b c, W a b → W c a → False) :
    ∃ P : Pairing m, (∀ j j', W j j' → P.π j = j') ∧ (∀ j j0, W j0 j → P.π j = j0) ∧
      ∀ j, (∀ j', ¬ W j j') → (∀ j0, ¬ W j0 j) → P.π j = j := by
  classical
  let π : Fin m → Fin m := fun j =>
    if h : ∃ j', W j j' then h.choose else if h' : ∃ j0, W j0 j then h'.choose else j
  have hA : ∀ j j', W j j' → π j = j' := by
    intro j j' hw
    have h : ∃ j', W j j' := ⟨j', hw⟩
    have e : π j = h.choose := dif_pos h
    rw [e]
    exact h2 j _ _ h.choose_spec hw
  have hB : ∀ j j0, W j0 j → π j = j0 := by
    intro j j0 hw
    have hn : ¬ ∃ j', W j j' := fun ⟨x, hx⟩ => hno j x j0 hx hw
    have h : ∃ j0, W j0 j := ⟨j0, hw⟩
    have e1 : π j = (if h' : ∃ j0, W j0 j then h'.choose else j) := dif_neg hn
    have e2 : (if h' : ∃ j0, W j0 j then h'.choose else j) = h.choose := dif_pos h
    rw [e1, e2]
    exact h3 _ _ j h.choose_spec hw
  have hC : ∀ j, (∀ j', ¬ W j j') → (∀ j0, ¬ W j0 j) → π j = j := by
    intro j h1 h1'
    have hn : ¬ ∃ j', W j j' := fun ⟨x, hx⟩ => h1 x hx
    have hn' : ¬ ∃ j0, W j0 j := fun ⟨x, hx⟩ => h1' x hx
    have e1 : π j = (if h' : ∃ j0, W j0 j then h'.choose else j) := dif_neg hn
    have e2 : (if h' : ∃ j0, W j0 j then h'.choose else j) = j := dif_neg hn'
    rw [e1, e2]
  have hinv : ∀ j, π (π j) = j := by
    intro j
    by_cases h : ∃ j', W j j'
    · obtain ⟨j', hj'⟩ := h
      rw [hA j j' hj', hB j' j hj']
    · by_cases h' : ∃ j0, W j0 j
      · obtain ⟨j0, hj0⟩ := h'
        rw [hB j j0 hj0, hA j0 j hj0]
      · push_neg at h h'
        rw [hC j h h', hC j h h']
  exact ⟨⟨π, hinv⟩, hA, hB, hC⟩
lemma qlk_card_iff {Q : Finset D} {p : D → Prop} [DecidablePred p] (hle : (Q.filter p).card ≤ 1) :
    ((Q.filter p).card = 1 ↔ ∃ x ∈ Q, p x) ∧ ((Q.filter p).card = 0 ↔ ¬ ∃ x ∈ Q, p x) := by
  have h : 0 < (Q.filter p).card ↔ ∃ x ∈ Q, p x :=
    Finset.card_pos.trans Finset.filter_nonempty_iff
  refine ⟨⟨fun h1 => h.1 (by omega), fun h1 => ?_⟩, ⟨fun h0 h1 => ?_, fun h1 => ?_⟩⟩
  · have := h.2 h1; omega
  · have := h.2 h1; omega
  · by_contra h0; exact h1 (h.1 (by omega))
namespace CylDisc
variable {CA : CylArc S} (CD : CylDisc CA)
public def qlk_rel (Q : Finset D) (j j' : Fin (CD.m' + 1)) : Prop :=
  ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j)) ∧
    ∃ ℓ : ℕ, (∀ i < ℓ, ¬ CA.Split (M.α ((M.famNext Q)^[i] d))) ∧
      CA.Split (M.α ((M.famNext Q)^[ℓ] d)) ∧
      CA.disc.vert (M.α ((M.famNext Q)^[ℓ] d)) = CA.disc.vert (CD.c (-j'))
lemma qlk_split_of_term {x : D} {j : Fin (CD.m' + 1)}
    (h : CA.disc.vert x = CA.disc.vert (CD.c (-j))) : CA.Split x :=
  (CA.split_iff_of_vert_eq (CA.vert_eq_of_disc_vert_eq h)).2 (CD.term_split _)
lemma qlk_term_inj {j j' : Fin (CD.m' + 1)}
    (h : CA.disc.vert (CD.c (-j)) = CA.disc.vert (CD.c (-j'))) : j = j' :=
  neg_injective (CD.hcv h)
lemma qlk_excl {Q : Finset D}
    (hcross : ∀ d ∈ Q, ∀ e ∈ Q, M.head e = M.vert d → CA.Split d →
      CA.disc.vert d ≠ CA.disc.vert (M.α e))
    {d e : D} (hd : d ∈ Q) (he : e ∈ Q) (hs : CA.Split d)
    (h : CA.disc.vert d = CA.disc.vert (M.α e)) : False :=
  hcross d hd e he (CA.vert_eq_of_disc_vert_eq h).symm hs h
lemma qlk_vert_α_eq {Q : Finset D} (hQ : M.IsFamily Q) {x : D} (hx : x ∈ Q) :
    M.vert (M.α x) = M.vert (M.famNext Q x) :=
  (hQ.vert_famNext hx).symm
lemma qlk_disc_step {Q : Finset D} (hQ : M.IsFamily Q) {x : D} (hx : x ∈ Q)
    (hns : ¬ CA.Split (M.α x)) : CA.disc.vert (M.α x) = CA.disc.vert (M.famNext Q x) :=
  CA.disc_vert_eq_of_not_split hns (qlk_vert_α_eq hQ hx)
lemma qlk_iter_inj {Q : Finset D} (hQ : M.IsFamily Q) (k : ℕ) {x y : D} (hx : x ∈ Q) (hy : y ∈ Q)
    (h : (M.famNext Q)^[k] x = (M.famNext Q)^[k] y) : x = y := by
  induction k generalizing x y with
  | zero => exact h
  | succ k ih =>
    have h' : (M.famNext Q)^[k] (M.famNext Q x) = (M.famNext Q)^[k] (M.famNext Q y) := h
    exact hQ.famNext_inj hx hy (ih (hQ.famNext_mem hx) (hQ.famNext_mem hy) h')
lemma qlk_exists_hit {Q : Finset D} (hQ : M.IsFamily Q) (hQ1 : M.famCycles Q = {Q})
    (hsplit : ∃ d ∈ Q, CA.Split d) {d : D} (hd : d ∈ Q) :
    ∃ ℓ : ℕ, CA.Split (M.α ((M.famNext Q)^[ℓ] d)) := by
  obtain ⟨d0, hd0, hs0⟩ := hsplit
  have hcyc : M.IsCyc Q := ⟨hQ, ⟨d, hd⟩, hQ1⟩
  obtain ⟨k, hk⟩ := hcyc.exists_iterate hd hd0
  obtain ⟨N, hN, hper⟩ := hQ.famNext_exists_period
  refine ⟨N + k - 1, ?_⟩
  have h1 : M.famNext Q ((M.famNext Q)^[N + k - 1] d) = d0 := by
    rw [← Function.iterate_succ_apply' (M.famNext Q), Nat.succ_eq_add_one,
      Nat.sub_add_cancel (by omega : 1 ≤ N + k), Function.iterate_add_apply, hk, hper d0 hd0]
  have hv : M.vert (M.α ((M.famNext Q)^[N + k - 1] d)) = M.vert d0 :=
    (qlk_vert_α_eq hQ (hQ.famNext_iterate_mem hd _)).trans (congrArg M.vert h1)
  exact (CA.split_iff_of_vert_eq hv).2 hs0
lemma qlk_card_out_le {Q : Finset D} (hQ : M.IsFamily Q) (w : CA.disc.Vertex) :
    (Q.filter fun d => CA.disc.vert d = w).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  rw [Finset.mem_filter] at ha hb
  exact hQ.out_unique ha.1 hb.1 (CA.vert_eq_of_disc_vert_eq (ha.2.trans hb.2.symm))
lemma qlk_card_in_le {Q : Finset D} (hQ : M.IsFamily Q) (w : CA.disc.Vertex) :
    (Q.filter fun e => CA.disc.vert (M.α e) = w).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  rw [Finset.mem_filter] at ha hb
  exact hQ.in_unique ha.1 hb.1 (CA.vert_eq_of_disc_vert_eq (ha.2.trans hb.2.symm))
lemma qlk_deg {Q : Finset D} (hQ : M.IsFamily Q) (w : CA.disc.Vertex) :
    (CA.disc.addApex CD.m' CD.c).degIn ((Q ∪ Q.image M.α).image Sum.inl)
        (CA.disc.apexIncl CD.c w) =
      (Q.filter fun d => CA.disc.vert d = w).card +
        (Q.filter fun e => CA.disc.vert (M.α e) = w).card := by
  have hc : Injective CD.c := CA.disc.injective_of_vert_comp CD.hcv
  have e1 : (((Q ∪ Q.image M.α).image Sum.inl).filter fun x =>
      (CA.disc.addApex CD.m' CD.c).vert x = CA.disc.apexIncl CD.c w) =
      ((Q.filter fun d => CA.disc.vert d = w) ∪
        (Q.filter fun e => CA.disc.vert (M.α e) = w).image M.α).image Sum.inl := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hv⟩
      rw [CA.disc.addApex_vert_inl hc, (CA.disc.apexIncl_injective hc).eq_iff] at hv
      rcases hy with hy | ⟨e, he, rfl⟩
      · exact ⟨y, Or.inl ⟨hy, hv⟩, rfl⟩
      · exact ⟨M.α e, Or.inr ⟨e, ⟨he, hv⟩, rfl⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      rw [CA.disc.addApex_vert_inl hc, (CA.disc.apexIncl_injective hc).eq_iff]
      rcases hy with ⟨hy, hv⟩ | ⟨e, ⟨he, hv⟩, rfl⟩
      · exact ⟨⟨y, Or.inl hy, rfl⟩, hv⟩
      · exact ⟨⟨M.α e, Or.inr ⟨e, he, rfl⟩, rfl⟩, hv⟩
  have hdisj : Disjoint (Q.filter fun d => CA.disc.vert d = w)
      ((Q.filter fun e => CA.disc.vert (M.α e) = w).image M.α) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx'
    exact hQ.α_not_mem e (Finset.mem_filter.1 he).1 (Finset.mem_filter.1 hx).1
  unfold CMap.degIn
  rw [e1, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ M.α.injective]
lemma qlk_reach {Q : Finset D} (hQ : M.IsFamily Q) {d : D} (hd : d ∈ Q) (ℓ : ℕ)
    (hℓ : ∀ i < ℓ, ¬ CA.Split (M.α ((M.famNext Q)^[i] d))) :
    (CA.disc.addApex CD.m' CD.c).FReach ((Q ∪ Q.image M.α).image Sum.inl)
      (CA.disc.apexIncl CD.c (CA.disc.vert d))
      (CA.disc.apexIncl CD.c (CA.disc.vert (M.α ((M.famNext Q)^[ℓ] d)))) := by
  have hc : Injective CD.c := CA.disc.injective_of_vert_comp CD.hcv
  have hstep : ∀ x ∈ Q, (CA.disc.addApex CD.m' CD.c).FReach ((Q ∪ Q.image M.α).image Sum.inl)
      (CA.disc.apexIncl CD.c (CA.disc.vert x)) (CA.disc.apexIncl CD.c (CA.disc.vert (M.α x))) :=
    fun x hx => Relation.ReflTransGen.single ⟨Sum.inl x,
      Finset.mem_image_of_mem _ (Finset.mem_union_left _ hx),
      CA.disc.addApex_vert_inl hc x, CA.disc.addApex_head_inl hc x⟩
  induction ℓ with
  | zero => exact hstep d hd
  | succ ℓ ih =>
    have h1 := ih (fun i hi => hℓ i (by omega))
    have hmem := hQ.famNext_iterate_mem hd ℓ
    have h2 : CA.disc.vert (M.α ((M.famNext Q)^[ℓ] d)) =
        CA.disc.vert ((M.famNext Q)^[ℓ + 1] d) := by
      rw [Function.iterate_succ_apply']
      exact qlk_disc_step hQ hmem (hℓ ℓ (by omega))
    rw [h2] at h1
    exact Relation.ReflTransGen.trans h1 (hstep _ (hQ.famNext_iterate_mem hd (ℓ + 1)))
lemma qlk_qSign {Q : Finset D} (j : Fin (CD.m' + 1)) :
    (CD.qSign Q j = 1 ↔ (∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j))) ∧
        ¬ ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j))) ∧
      (CD.qSign Q j = -1 ↔ (¬ ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j))) ∧
        ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j))) ∧
      (CD.qSign Q j = 0 ↔ ((∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j))) ↔
        ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j)))) := by
  unfold qSign
  by_cases h1 : ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j)) <;>
    by_cases h2 : ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j))
  · rw [if_pos h1, if_pos h2]; simp [h1, h2]
  · rw [if_pos h1, if_neg h2]; simp [h1, h2]
  · rw [if_neg h1, if_pos h2]; simp [h1, h2]
  · rw [if_neg h1, if_neg h2]; simp [h1, h2]
lemma qlk_rel_exists {Q : Finset D} (hQ : M.IsFamily Q) (hQ1 : M.famCycles Q = {Q})
    (hsplit : ∃ d ∈ Q, CA.Split d) {j : Fin (CD.m' + 1)}
    (hout : ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j))) : ∃ j', CD.qlk_rel Q j j' := by
  classical
  obtain ⟨d, hd, hdv⟩ := hout
  have hex := qlk_exists_hit hQ hQ1 hsplit hd
  obtain ⟨j', hj'⟩ := CD.split _ (Nat.find_spec hex)
  exact ⟨j', d, hd, hdv, Nat.find hex, fun i hi => Nat.find_min hex hi, Nat.find_spec hex, hj'⟩
lemma qlk_rel_func {Q : Finset D} (hQ : M.IsFamily Q) {j a b : Fin (CD.m' + 1)}
    (ha : CD.qlk_rel Q j a) (hb : CD.qlk_rel Q j b) : a = b := by
  obtain ⟨d1, hd1, hv1, ℓ1, hmin1, hs1, he1⟩ := ha
  obtain ⟨d2, hd2, hv2, ℓ2, hmin2, hs2, he2⟩ := hb
  have hd : d1 = d2 := hQ.out_unique hd1 hd2 (CA.vert_eq_of_disc_vert_eq (hv1.trans hv2.symm))
  subst hd
  have hℓ : ℓ1 = ℓ2 := by
    rcases lt_trichotomy ℓ1 ℓ2 with h | h | h
    · exact absurd hs1 (hmin2 ℓ1 h)
    · exact h
    · exact absurd hs2 (hmin1 ℓ2 h)
  subst hℓ
  exact CD.qlk_term_inj (he1.symm.trans he2)
lemma qlk_rel_inj {Q : Finset D} (hQ : M.IsFamily Q) {a b j : Fin (CD.m' + 1)}
    (ha : CD.qlk_rel Q a j) (hb : CD.qlk_rel Q b j) : a = b := by
  have key : ∀ {d1 d2 : D} {ℓ1 ℓ2 : ℕ}, d1 ∈ Q → d2 ∈ Q → CA.Split d1 →
      (∀ i < ℓ2, ¬ CA.Split (M.α ((M.famNext Q)^[i] d2))) → ℓ1 ≤ ℓ2 →
      (M.famNext Q)^[ℓ1] d1 = (M.famNext Q)^[ℓ2] d2 → d1 = d2 := by
    intro d1 d2 ℓ1 ℓ2 hd1 hd2 hs1 hmin2 hle heq
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Function.iterate_add_apply] at heq
    have h1 : d1 = (M.famNext Q)^[t] d2 :=
      qlk_iter_inj hQ ℓ1 hd1 (hQ.famNext_iterate_mem hd2 t) heq
    rcases t with _ | t
    · exact h1
    · exfalso
      rw [Function.iterate_succ_apply'] at h1
      rw [h1] at hs1
      have hs : CA.Split (M.α ((M.famNext Q)^[t] d2)) :=
        (CA.split_iff_of_vert_eq (qlk_vert_α_eq hQ (hQ.famNext_iterate_mem hd2 t))).2 hs1
      exact hmin2 t (by omega) hs
  obtain ⟨d1, hd1, hv1, ℓ1, hmin1, hs1, he1⟩ := ha
  obtain ⟨d2, hd2, hv2, ℓ2, hmin2, hs2, he2⟩ := hb
  have hsp1 : CA.Split d1 := CD.qlk_split_of_term hv1
  have hsp2 : CA.Split d2 := CD.qlk_split_of_term hv2
  have hend : (M.famNext Q)^[ℓ1] d1 = (M.famNext Q)^[ℓ2] d2 :=
    hQ.in_unique (hQ.famNext_iterate_mem hd1 ℓ1) (hQ.famNext_iterate_mem hd2 ℓ2)
      (CA.vert_eq_of_disc_vert_eq (he1.trans he2.symm))
  have hd : d1 = d2 := by
    rcases le_total ℓ1 ℓ2 with h | h
    · exact key hd1 hd2 hsp1 hmin2 h hend
    · exact (key hd2 hd1 hsp2 hmin1 h hend.symm).symm
  subst hd
  exact CD.qlk_term_inj (hv1.symm.trans hv2)
lemma qlk_rel_sign {Q : Finset D} (hQ : M.IsFamily Q)
    (hcross : ∀ d ∈ Q, ∀ e ∈ Q, M.head e = M.vert d → CA.Split d →
      CA.disc.vert d ≠ CA.disc.vert (M.α e))
    {j j' : Fin (CD.m' + 1)} (h : CD.qlk_rel Q j j') :
    CD.qSign Q j = 1 ∧ CD.qSign Q j' = -1 := by
  obtain ⟨d, hd, hdv, ℓ, -, -, he⟩ := h
  refine ⟨(CD.qlk_qSign (Q := Q) j).1.2 ⟨⟨d, hd, hdv⟩, ?_⟩,
    (CD.qlk_qSign (Q := Q) j').2.1.2 ⟨?_, _, hQ.famNext_iterate_mem hd ℓ, he⟩⟩
  · rintro ⟨e, he', hev⟩
    exact qlk_excl hcross hd he' (CD.qlk_split_of_term hdv) (hdv.trans hev.symm)
  · rintro ⟨d', hd', hd'v⟩
    exact qlk_excl hcross hd' (hQ.famNext_iterate_mem hd ℓ) (CD.qlk_split_of_term hd'v)
      (hd'v.trans he.symm)
lemma qlk_rel_back {Q : Finset D} (hQ : M.IsFamily Q) {j' : Fin (CD.m' + 1)}
    (hin : ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j'))) :
    ∃ j, CD.qlk_rel Q j j' := by
  classical
  obtain ⟨e, he, hev⟩ := hin
  obtain ⟨N, hN, hper⟩ := hQ.famNext_exists_period
  have hsα : CA.Split (M.α e) := CD.qlk_split_of_term hev
  have hP1 : CA.Split ((M.famNext Q)^[1] e) :=
    (CA.split_iff_of_vert_eq (qlk_vert_α_eq hQ he)).1 hsα
  have hr1 : 1 ≤ Nat.findGreatest (fun r => CA.Split ((M.famNext Q)^[r] e)) N :=
    Nat.le_findGreatest (by omega) hP1
  have hrN : Nat.findGreatest (fun r => CA.Split ((M.famNext Q)^[r] e)) N ≤ N :=
    Nat.findGreatest_le N
  have hsr : CA.Split ((M.famNext Q)^[Nat.findGreatest (fun r => CA.Split ((M.famNext Q)^[r] e)) N] e) :=
    Nat.findGreatest_spec (P := fun r => CA.Split ((M.famNext Q)^[r] e)) (by omega : 1 ≤ N) hP1
  have hgt : ∀ k, Nat.findGreatest (fun r => CA.Split ((M.famNext Q)^[r] e)) N < k → k ≤ N →
      ¬ CA.Split ((M.famNext Q)^[k] e) := fun k h1 h2 => Nat.findGreatest_is_greatest h1 h2
  generalize Nat.findGreatest (fun r => CA.Split ((M.famNext Q)^[r] e)) N = r at hr1 hrN hsr hgt
  have hrmem : (M.famNext Q)^[r] e ∈ Q := hQ.famNext_iterate_mem he r
  obtain ⟨j, hj⟩ := CD.split _ hsr
  have hback : (M.famNext Q)^[N - r] ((M.famNext Q)^[r] e) = e := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hrN, hper e he]
  refine ⟨j, (M.famNext Q)^[r] e, hrmem, hj, N - r, fun i hi => ?_, ?_, ?_⟩
  · have hmem : (M.famNext Q)^[i] ((M.famNext Q)^[r] e) ∈ Q := hQ.famNext_iterate_mem hrmem i
    rw [CA.split_iff_of_vert_eq (qlk_vert_α_eq hQ hmem),
      ← Function.iterate_succ_apply' (M.famNext Q), ← Function.iterate_add_apply]
    exact hgt _ (by omega) (by omega)
  · rw [hback]; exact hsα
  · rw [hback]; exact hev
theorem exists_qLinkage' (hMs : M.IsSimple) (hZ : S.cut.IsSphere) {Q : Finset D}
    (hQ : M.IsFamily Q) (hQ1 : M.famCycles Q = {Q}) (hsplit : ∃ d ∈ Q, CA.Split d)
    (hcross : ∀ d ∈ Q, ∀ e ∈ Q, M.head e = M.vert d → CA.Split d →
      CA.disc.vert d ≠ CA.disc.vert (M.α e)) :
    ∃ P : Pairing (CD.m' + 1),
      (CD.K hMs hZ).IsLinkage P ((Q ∪ Q.image M.α).image Sum.inl) ∧
      (∀ j, P.π j = j ↔ CD.qSign Q j = 0) ∧
      (∀ j, P.π j ≠ j → CD.qSign Q j + CD.qSign Q (P.π j) = 0) ∧
      ∀ j, CD.qSign Q j = 1 → ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j)) ∧
        ∃ ℓ : ℕ, (∀ i < ℓ, ¬ CA.Split (M.α ((M.famNext Q)^[i] d))) ∧
          CA.Split (M.α ((M.famNext Q)^[ℓ] d)) ∧
          CA.disc.vert (M.α ((M.famNext Q)^[ℓ] d)) = CA.disc.vert (CD.c (-(P.π j))) := by
  have hc : Injective CD.c := CA.disc.injective_of_vert_comp CD.hcv
  obtain ⟨P, hPA, hPB, hPC⟩ := qlk_pairing_of_rel (CD.qlk_rel Q)
    (fun j a b ha hb => CD.qlk_rel_func hQ ha hb) (fun a b j ha hb => CD.qlk_rel_inj hQ ha hb)
    (fun a b c hab hca => by
      have h1 := (CD.qlk_rel_sign hQ hcross hab).1
      have h2 := (CD.qlk_rel_sign hQ hcross hca).2
      omega)
  have hpos : ∀ j, CD.qSign Q j = 1 → ∃ j', CD.qlk_rel Q j j' := fun j hj =>
    CD.qlk_rel_exists hQ hQ1 hsplit ((CD.qlk_qSign (Q := Q) j).1.1 hj).1
  have hneg : ∀ j, CD.qSign Q j = -1 → ∃ j0, CD.qlk_rel Q j0 j := fun j hj =>
    CD.qlk_rel_back hQ ((CD.qlk_qSign (Q := Q) j).2.1.1 hj).2
  have hcases : ∀ j, CD.qSign Q j = 1 ∨ CD.qSign Q j = -1 ∨ CD.qSign Q j = 0 := by
    intro j
    have h := CD.qlk_qSign (Q := Q) j
    by_cases h1 : ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j)) <;>
      by_cases h2 : ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j))
    · exact Or.inr (Or.inr (h.2.2.2 ⟨fun _ => h2, fun _ => h1⟩))
    · exact Or.inl (h.1.2 ⟨h1, h2⟩)
    · exact Or.inr (Or.inl (h.2.1.2 ⟨h1, h2⟩))
    · exact Or.inr (Or.inr (h.2.2.2 ⟨fun h' => absurd h' h1, fun h' => absurd h' h2⟩))
  have hfix : ∀ j, P.π j = j ↔ CD.qSign Q j = 0 := by
    intro j
    constructor
    · intro hj
      rcases hcases j with h | h | h
      · obtain ⟨j', hj'⟩ := hpos j h
        have e := hPA j j' hj'
        rw [hj] at e
        subst e
        have := (CD.qlk_rel_sign hQ hcross hj').2
        omega
      · obtain ⟨j0, hj0⟩ := hneg j h
        have e := hPB j j0 hj0
        rw [hj] at e
        subst e
        have := (CD.qlk_rel_sign hQ hcross hj0).1
        omega
      · exact h
    · intro h
      refine hPC j (fun j' hj' => ?_) (fun j0 hj0 => ?_)
      · have := (CD.qlk_rel_sign hQ hcross hj').1; omega
      · have := (CD.qlk_rel_sign hQ hcross hj0).2; omega
  have hsum : ∀ j, P.π j ≠ j → CD.qSign Q j + CD.qSign Q (P.π j) = 0 := by
    intro j hj
    rcases hcases j with h | h | h
    · obtain ⟨j', hj'⟩ := hpos j h
      have := (CD.qlk_rel_sign hQ hcross hj').2
      rw [hPA j j' hj']
      omega
    · obtain ⟨j0, hj0⟩ := hneg j h
      have := (CD.qlk_rel_sign hQ hcross hj0).1
      rw [hPB j j0 hj0]
      omega
    · exact absurd ((hfix j).2 h) hj
  have hwalk : ∀ j, CD.qSign Q j = 1 → CD.qlk_rel Q j (P.π j) := fun j hj => by
    obtain ⟨j', hj'⟩ := hpos j hj
    rw [hPA j j' hj']
    exact hj'
  have hterm : ∀ j : Fin (CD.m' + 1), ¬ ((∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j))) ∧
      ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j))) := by
    rintro j ⟨⟨d, hd, hdv⟩, ⟨e, he, hev⟩⟩
    exact qlk_excl hcross hd he (CD.qlk_split_of_term hdv) (hdv.trans hev.symm)
  have ht : ∀ j : Fin (CD.m' + 1), (CD.K hMs hZ).t j =
      CA.disc.apexIncl CD.c (CA.disc.vert (CD.c (-j))) := fun j =>
    CA.disc.apexDisc_t (CA.disc_isSimple hMs) (CA.disc_isSphere hZ) CD.hcv CD.hB CD.hseg j
  have hω : (CD.K hMs hZ).ω = CA.disc.apexVertex CD.m' CD.c := rfl
  have hvl : ∀ d : D, (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d) =
      CA.disc.apexIncl CD.c (CA.disc.vert d) := fun d => CA.disc.addApex_vert_inl hc d
  have hFα : ∀ x ∈ (Q ∪ Q.image M.α).image Sum.inl,
      (CA.disc.addApex CD.m' CD.c).α x ∈ (Q ∪ Q.image M.α).image Sum.inl := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    refine Finset.mem_image.2 ⟨M.α y, ?_, rfl⟩
    rcases Finset.mem_union.1 hy with hy | hy
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy)
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hy
      rw [M.α_α]
      exact Finset.mem_union_left _ he
  have hdegω : (CA.disc.addApex CD.m' CD.c).degIn ((Q ∪ Q.image M.α).image Sum.inl)
      (CA.disc.apexVertex CD.m' CD.c) = 0 := by
    unfold CMap.degIn
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
    rw [hvl]
    exact CA.disc.apexIncl_ne_apexVertex hc _
  refine ⟨P, ⟨hFα, ?_, ?_, ?_, ?_, ?_, ?_⟩, hfix, hsum, fun j hj => hwalk j hj⟩
  ·
    intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
    rw [hvl, hω]
    exact CA.disc.apexIncl_ne_apexVertex hc _
  ·
    intro v
    rcases CA.disc.eq_apexVertex_or_apexIncl hc v with rfl | ⟨w, rfl⟩
    · rw [hdegω]; omega
    · rw [CD.qlk_deg hQ w]
      have h1 := qlk_card_out_le (CA := CA) hQ w
      have h2 := qlk_card_in_le (CA := CA) hQ w
      omega
  ·
    show ∀ i : Fin (CD.m' + 1), _
    intro i
    rw [ht i, CD.qlk_deg hQ]
    have hle1 := qlk_card_out_le (CA := CA) hQ (CA.disc.vert (CD.c (-i)))
    have hle2 := qlk_card_in_le (CA := CA) hQ (CA.disc.vert (CD.c (-i)))
    split_ifs with hπ
    · have h := (hfix i).1 hπ
      have hx := (CD.qlk_qSign (Q := Q) i).2.2.1 h
      have := (qlk_card_iff hle1).2.2 (fun ho => hterm i ⟨ho, hx.1 ho⟩)
      have := (qlk_card_iff hle2).2.2 (fun hi => hterm i ⟨hx.2 hi, hi⟩)
      omega
    · rcases hcases i with h | h | h
      · have hx := (CD.qlk_qSign (Q := Q) i).1.1 h
        have := (qlk_card_iff hle1).1.2 hx.1
        have := (qlk_card_iff hle2).2.2 hx.2
        omega
      · have hx := (CD.qlk_qSign (Q := Q) i).2.1.1 h
        have := (qlk_card_iff hle1).2.2 hx.1
        have := (qlk_card_iff hle2).1.2 hx.2
        omega
      · exact absurd ((hfix i).2 h) hπ
  ·
    intro v hv
    rcases CA.disc.eq_apexVertex_or_apexIncl hc v with rfl | ⟨w, rfl⟩
    · rw [hdegω]; omega
    · rw [CD.qlk_deg hQ w]
      obtain ⟨x, rfl⟩ := CA.disc.vert_surjective w
      have hns : ¬ CA.Split x := by
        intro hs
        obtain ⟨j, hj⟩ := CD.split x hs
        exact hv j (by rw [ht j, hj])
      have hiff : (∃ d ∈ Q, CA.disc.vert d = CA.disc.vert x) ↔
          ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert x := by
        have hconv : ∀ y, CA.disc.vert y = CA.disc.vert x ↔ M.vert y = M.vert x := fun y =>
          ⟨CA.vert_eq_of_disc_vert_eq, fun h => (CA.disc_vert_eq_of_not_split hns h.symm).symm⟩
        simp only [hconv]
        exact (hQ.exists_head_iff (M.vert x)).symm
      have hle1 := qlk_card_out_le (CA := CA) hQ (CA.disc.vert x)
      have hle2 := qlk_card_in_le (CA := CA) hQ (CA.disc.vert x)
      by_cases ho : ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert x
      · have := (qlk_card_iff hle1).1.2 ho
        have := (qlk_card_iff hle2).1.2 (hiff.1 ho)
        omega
      · have := (qlk_card_iff hle1).2.2 ho
        have := (qlk_card_iff hle2).2.2 (fun hi => ho (hiff.2 hi))
        omega
  ·
    intro i
    rcases hcases i with h | h | h
    · obtain ⟨d, hd, hdv, ℓ, hmin, -, hend⟩ := hwalk i h
      rw [ht i, ht (P.π i), ← hdv, ← hend]
      exact CD.qlk_reach hQ hd ℓ hmin
    · obtain ⟨j0, hj0⟩ := hneg i h
      rw [hPB i j0 hj0]
      obtain ⟨d, hd, hdv, ℓ, hmin, -, hend⟩ := hj0
      have := CD.qlk_reach hQ hd ℓ hmin
      rw [hdv, hend] at this
      rw [ht i, ht j0]
      exact qlk_freach_symm hFα this
    · rw [(hfix i).2 h]
      exact Relation.ReflTransGen.refl
  ·
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    rw [hvl]
    have hQcase : ∀ d ∈ Q, ∃ i, (CA.disc.addApex CD.m' CD.c).FReach
        ((Q ∪ Q.image M.α).image Sum.inl) (CA.disc.apexIncl CD.c (CA.disc.vert d))
        ((CD.K hMs hZ).t i) := by
      intro d hd
      obtain ⟨ℓ, hmin, hs⟩ : ∃ ℓ : ℕ, (∀ i < ℓ, ¬ CA.Split (M.α ((M.famNext Q)^[i] d))) ∧
          CA.Split (M.α ((M.famNext Q)^[ℓ] d)) := by
        classical
        have hex := qlk_exists_hit hQ hQ1 hsplit hd
        exact ⟨Nat.find hex, fun i hi => Nat.find_min hex hi, Nat.find_spec hex⟩
      obtain ⟨j, hj⟩ := CD.split _ hs
      refine ⟨j, ?_⟩
      rw [ht j, ← hj]
      exact CD.qlk_reach hQ hd ℓ hmin
    rcases Finset.mem_union.1 hy with hy | hy
    · exact hQcase y hy
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hy
      by_cases hs : CA.Split (M.α e)
      · obtain ⟨j, hj⟩ := CD.split _ hs
        refine ⟨j, ?_⟩
        rw [ht j, ← hj]
        exact Relation.ReflTransGen.refl
      · rw [qlk_disc_step hQ he hs]
        exact hQcase _ (hQ.famNext_mem he)
end CylDisc
end GNW.CMap
end

-- === MOD 273: GNW.TorusSixDiscLink ===
section
open Equiv Function Fin.NatCast
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
namespace CylDisc
variable {CA : CylArc S} (CD : CylDisc CA)
theorem exists_qLinkage (hMs : M.IsSimple) (hZ : S.cut.IsSphere) {Q : Finset D}
    (hQ : M.IsFamily Q) (hQ1 : M.famCycles Q = {Q}) (hsplit : ∃ d ∈ Q, CA.Split d)
    (hcross : ∀ d ∈ Q, ∀ e ∈ Q, M.head e = M.vert d → CA.Split d →
      CA.disc.vert d ≠ CA.disc.vert (M.α e)) :
    ∃ P : Pairing (CD.m' + 1),
      (CD.K hMs hZ).IsLinkage P ((Q ∪ Q.image M.α).image Sum.inl) ∧
      (∀ j, P.π j = j ↔ CD.qSign Q j = 0) ∧
      (∀ j, P.π j ≠ j → CD.qSign Q j + CD.qSign Q (P.π j) = 0) ∧
      ∀ j, CD.qSign Q j = 1 → ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j)) ∧
        ∃ ℓ : ℕ, (∀ i < ℓ, ¬ CA.Split (M.α ((M.famNext Q)^[i] d))) ∧
          CA.Split (M.α ((M.famNext Q)^[ℓ] d)) ∧
          CA.disc.vert (M.α ((M.famNext Q)^[ℓ] d)) = CA.disc.vert (CD.c (-(P.π j))) := by
  exact CD.exists_qLinkage' hMs hZ hQ hQ1 hsplit hcross
end CylDisc
namespace CylArc
variable {CA : CylArc S}
open GNW.CMap.TorusCoords in
theorem cross_of_profile (hS : S.IsSimple) {Q : Finset D} (hQ : M.IsFamily Q)
    (hpos : PosCross S Q) (hprof : ∀ k, CA.QUp Q k ∨ CA.QDown Q k) :
    ∀ d ∈ Q, ∀ e ∈ Q, M.head e = M.vert d → CA.Split d → CA.disc.vert d ≠ CA.disc.vert (M.α e) := by
  intro d hd e he hed hsplit hdv
  have hZ : S.cut.vert d = S.cut.vert (M.α e) := CA.sdl_cut_vert_of_disc hdv
  by_cases hSv : ∃ i, M.vert d = S.vertex i
  · obtain ⟨i, hi⟩ := hSv
    obtain ⟨-, hout, hin⟩ := posCross_local hQ hpos i
    have h1 : d ∈ S.sector i := hout d hd hi
    have h2 : M.α e ∉ S.sector i := hin e he (hed.trans hi)
    exact h2 ((VFCurve.cut_vert_eq_outC_iff hS i _).1
      (hZ.symm.trans ((VFCurve.cut_vert_eq_outC_iff hS i d).2 h1)))
  · have hk' : ∃ k, S.cut.vert d = CA.arc.vertex k := by
      rcases hsplit with ⟨i, hi⟩ | hk
      · exact absurd ⟨i, hi⟩ hSv
      · exact hk
    obtain ⟨k, hk⟩ := hk'
    have hvd : M.vert d = M.vert (CA.arc.inC k) :=
      VFCurve.vert_eq_of_cut_vert_eq (S := S) (d' := CA.arc.inC k) hk
    rcases hprof k with hU | hD
    · obtain ⟨⟨o, hoQ, hos⟩, hnot⟩ := hU
      have hov : M.vert o = M.vert d :=
        (VFCurve.vert_eq_of_cut_vert_eq (S := S) (CMap.vert_of_mem_sectorOf S.cut hos)).trans hvd.symm
      have hod : o = d := hQ.out_unique hoQ hd hov
      subst hod
      have h1 := (CA.disc_vert_eq_outC_iff hS k o).2 hos
      exact hnot e he ((CA.disc_vert_eq_outC_iff hS k _).1 (hdv.symm.trans h1))
    · obtain ⟨hnot, ⟨e', he'Q, he's⟩⟩ := hD
      have h3 : M.vert (M.α e') = M.vert (CA.arc.inC k) :=
        VFCurve.vert_eq_of_cut_vert_eq (S := S) (CMap.vert_of_mem_sectorOf S.cut he's)
      have hev : M.head e' = M.head e := by
        show M.vert (M.α e') = M.head e
        rw [hed]
        exact h3.trans hvd.symm
      have hee : e' = e := hQ.in_unique he'Q he hev
      subst hee
      have h1 := (CA.disc_vert_eq_outC_iff hS k _).2 he's
      exact hnot d hd ((CA.disc_vert_eq_outC_iff hS k d).1 (hdv.trans h1))
open GNW.CMap.TorusCoords in
theorem onQ_of_profile (hS : S.IsSimple) {Q : Finset D} (hQ : M.IsFamily Q)
    (hpos : PosCross S Q) (hprof : ∀ k, CA.QUp Q k ∨ CA.QDown Q k) :
    ∀ d, CA.Split d → ∃ q ∈ Q, M.vert q = M.vert d := by
  intro d hsplit
  rcases hsplit with ⟨i, hi⟩ | ⟨k, hk⟩
  · obtain ⟨⟨q, hq, hqs⟩, -, -⟩ := posCross_local hQ hpos i
    exact ⟨q, hq, (VFCurve.mem_sector_vert hqs).trans hi.symm⟩
  · have hvd : M.vert d = M.vert (CA.arc.inC k) :=
      VFCurve.vert_eq_of_cut_vert_eq (S := S) (d' := CA.arc.inC k) hk
    rcases hprof k with hU | hD
    · obtain ⟨⟨o, hoQ, hos⟩, -⟩ := hU
      exact ⟨o, hoQ, (VFCurve.vert_eq_of_cut_vert_eq (S := S)
        (CMap.vert_of_mem_sectorOf S.cut hos)).trans hvd.symm⟩
    · obtain ⟨-, ⟨e, he, hes⟩⟩ := hD
      have h3 : M.vert (M.α e) = M.vert (CA.arc.inC k) :=
        VFCurve.vert_eq_of_cut_vert_eq (S := S) (CMap.vert_of_mem_sectorOf S.cut hes)
      obtain ⟨q, hq, hqv⟩ := (hQ.exists_head_iff (M.head e)).1 ⟨e, he, rfl⟩
      exact ⟨q, hq, hqv.trans (h3.trans hvd.symm)⟩
end CylArc
namespace CylDisc
variable {CA : CylArc S} (CD : CylDisc CA)
open GNW.CMap.TorusCoords in
theorem qSign_layout (hS : S.IsSimple) (hL0 : CA.bL = S.hOut) {Q : Finset D} (hQ : M.IsFamily Q)
    (hpos : PosCross S Q) {p : ℕ} (hpm : p < CA.m) (hup : ∀ k : Fin (CA.m + 1), k.val ≤ p → CA.QUp Q k)
    (hdown : ∀ k : Fin (CA.m + 1), p < k.val → CA.QDown Q k) (L : CD.Layout) :
    (∀ t : ℕ, t ≤ p → CD.qSign Q (L.j₀ + (t : Fin (CD.m' + 1)) * L.dir) = 1) ∧
    (∀ t : ℕ, p < t → t ≤ CA.m → CD.qSign Q (L.j₀ + (t : Fin (CD.m' + 1)) * L.dir) = -1) ∧
    (∀ t : ℕ, CA.m < t → t ≤ CA.m + L.nR → CD.qSign Q (L.j₀ + (t : Fin (CD.m' + 1)) * L.dir) = -1) ∧
    (CD.qSign Q (L.j₀ + ((CA.m + 1 + L.nR : ℕ) : Fin (CD.m' + 1)) * L.dir) = 1 ∨
      CD.qSign Q (L.j₀ + ((CA.m + 1 + L.nR : ℕ) : Fin (CD.m' + 1)) * L.dir) = 0) ∧
    (∀ t : ℕ, 0 < t → t < CA.m - p →
      CD.qSign Q (L.j₀ + ((CA.m + 1 + L.nR + t : ℕ) : Fin (CD.m' + 1)) * L.dir) = 1) ∧
    (∀ t : ℕ, CA.m - p ≤ t → t < CA.m →
      CD.qSign Q (L.j₀ + ((CA.m + 1 + L.nR + t : ℕ) : Fin (CD.m' + 1)) * L.dir) = -1) ∧
    (CD.qSign Q (L.j₀ + ((2 * CA.m + 1 + L.nR : ℕ) : Fin (CD.m' + 1)) * L.dir) = -1 ∨
      CD.qSign Q (L.j₀ + ((2 * CA.m + 1 + L.nR : ℕ) : Fin (CD.m' + 1)) * L.dir) = 0) ∧
    (∀ t : ℕ, 2 * CA.m + 1 + L.nR < t → t < CD.m' + 1 →
      CD.qSign Q (L.j₀ + (t : Fin (CD.m' + 1)) * L.dir) = 1) := by
  exact CD.qSign_layout' hS hL0 hQ hpos hpm hup hdown L
open GNW.CMap.TorusCoords in
theorem peak_not_both (hS : S.IsSimple) {Q : Finset D} (hQ : M.IsFamily Q)
    (hQ1 : M.famCycles Q = {Q}) (hQS : ∃ d ∈ Q, ∃ i, M.vert d = S.vertex i)
    (hpos : PosCross S Q)
    {P : Pairing (CD.m' + 1)}
    (hfix : ∀ j, P.π j = j ↔ CD.qSign Q j = 0)
    (hP : ∀ j, CD.qSign Q j = 1 → ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j)) ∧
        ∃ ℓ : ℕ, (∀ i < ℓ, ¬ CA.Split (M.α ((M.famNext Q)^[i] d))) ∧
          CA.Split (M.α ((M.famNext Q)^[ℓ] d)) ∧
          CA.disc.vert (M.α ((M.famNext Q)^[ℓ] d)) = CA.disc.vert (CD.c (-(P.π j))))
    (hsym : ∀ j, P.π j ≠ j → CD.qSign Q j + CD.qSign Q (P.π j) = 0)
    {p : ℕ} (hpm : p < CA.m) (L : CD.Layout) :
    ¬ (P.π (L.j₀ + (p : Fin (CD.m' + 1)) * L.dir) = L.j₀ + ((p + 1 : ℕ) : Fin (CD.m' + 1)) * L.dir ∧
      P.π (L.j₀ + ((CA.m + 1 + L.nR + (CA.m - p - 1) : ℕ) : Fin (CD.m' + 1)) * L.dir) =
        L.j₀ + ((CA.m + 1 + L.nR + (CA.m - p) : ℕ) : Fin (CD.m' + 1)) * L.dir) := by
  exact CD.peak_not_both' hS hQ hQ1 hQS hpos hfix hP hsym hpm L
end CylDisc
end GNW.CMap
end

-- === MOD 274: GNW.TorusSixLeavesAux ===
section
open Equiv Function Fin.NatCast
namespace GNW.CMap
theorem layout_sign_class (nK m p nR : ℕ) (s : ℕ → ℤ) (hpm : p < m)
    (hi_up : ∀ t : ℕ, t ≤ p → s t = 1)
    (hi_down : ∀ t : ℕ, p < t → t ≤ m → s t = -1)
    (sR : ∀ t : ℕ, m < t → t ≤ m + nR → s t = -1)
    (lo_last : s (m + 1 + nR) = 1 ∨ s (m + 1 + nR) = 0)
    (lo_up : ∀ t : ℕ, 0 < t → t < m - p → s (m + 1 + nR + t) = 1)
    (lo_down : ∀ t : ℕ, m - p ≤ t → t < m → s (m + 1 + nR + t) = -1)
    (lo_first : s (2 * m + 1 + nR) = -1 ∨ s (2 * m + 1 + nR) = 0)
    (sL : ∀ t : ℕ, 2 * m + 1 + nR < t → t < nK → s t = 1) (t : ℕ) (ht : t < nK) :
    (s t = 1 ∧ (t ≤ p ∨ (m + 1 + nR ≤ t ∧ t ≤ 2 * m + nR - p) ∨ 2 * m + 1 + nR < t)) ∨
    (s t = -1 ∧ ((p < t ∧ t ≤ m + nR) ∨ (2 * m + nR - p < t ∧ t ≤ 2 * m + 1 + nR))) ∨
    (s t = 0 ∧ (t = m + 1 + nR ∨ t = 2 * m + 1 + nR)) := by
  by_cases h1 : t ≤ p
  · exact Or.inl ⟨hi_up t h1, Or.inl h1⟩
  by_cases h2 : t ≤ m
  · exact Or.inr (Or.inl ⟨hi_down t (by omega) h2, Or.inl ⟨by omega, by omega⟩⟩)
  by_cases h3 : t ≤ m + nR
  · exact Or.inr (Or.inl ⟨sR t (by omega) h3, Or.inl ⟨by omega, h3⟩⟩)
  by_cases h4 : t = m + 1 + nR
  · subst h4
    rcases lo_last with h | h
    · exact Or.inl ⟨h, Or.inr (Or.inl ⟨le_refl _, by omega⟩)⟩
    · exact Or.inr (Or.inr ⟨h, Or.inl rfl⟩)
  by_cases h5 : t < 2 * m + 1 + nR
  · obtain ⟨u, rfl⟩ : ∃ u, t = m + 1 + nR + u := ⟨t - (m + 1 + nR), by omega⟩
    by_cases h6 : u < m - p
    · exact Or.inl ⟨lo_up u (by omega) h6, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
    · exact Or.inr (Or.inl ⟨lo_down u (by omega) (by omega), Or.inr ⟨by omega, by omega⟩⟩)
  by_cases h7 : t = 2 * m + 1 + nR
  · subst h7
    rcases lo_first with h | h
    · exact Or.inr (Or.inl ⟨h, Or.inr ⟨by omega, le_refl _⟩⟩)
    · exact Or.inr (Or.inr ⟨h, Or.inr rfl⟩)
  · exact Or.inl ⟨sL t (by omega) ht, Or.inr (Or.inr (by omega))⟩
theorem layout_sign_change (nK m p nR : ℕ) (s : ℕ → ℤ) (hpm : p < m)
    (hsize : 2 * m + 2 + nR ≤ nK)
    (hi_up : ∀ t : ℕ, t ≤ p → s t = 1)
    (hi_down : ∀ t : ℕ, p < t → t ≤ m → s t = -1)
    (sR : ∀ t : ℕ, m < t → t ≤ m + nR → s t = -1)
    (lo_last : s (m + 1 + nR) = 1 ∨ s (m + 1 + nR) = 0)
    (lo_up : ∀ t : ℕ, 0 < t → t < m - p → s (m + 1 + nR + t) = 1)
    (lo_down : ∀ t : ℕ, m - p ≤ t → t < m → s (m + 1 + nR + t) = -1)
    (lo_first : s (2 * m + 1 + nR) = -1 ∨ s (2 * m + 1 + nR) = 0)
    (sL : ∀ t : ℕ, 2 * m + 1 + nR < t → t < nK → s t = 1) (b : ℕ) (hb : b < nK)
    (_h0 : s b ≠ 0) (hsum : s b + s ((b + 1) % nK) = 0) :
    b = p ∨ b = m + nR ∨ b = m + 1 + nR + (m - p - 1) ∨ b = 2 * m + 1 + nR := by
  have hb' : (b + 1) % nK < nK := Nat.mod_lt _ (by omega)
  have hc := layout_sign_class nK m p nR s hpm hi_up hi_down sR lo_last lo_up lo_down lo_first
    sL b hb
  have hc' := layout_sign_class nK m p nR s hpm hi_up hi_down sR lo_last lo_up lo_down lo_first
    sL _ hb'
  have hmod : (b + 1) % nK = b + 1 ∨ ((b + 1) % nK = 0 ∧ b + 1 = nK) := by
    rcases Nat.lt_or_ge (b + 1) nK with h | h
    · exact Or.inl (Nat.mod_eq_of_lt h)
    · have h' : b + 1 = nK := by omega
      exact Or.inr ⟨by rw [h', Nat.mod_self], h'⟩
  generalize (b + 1) % nK = b' at hc' hmod hsum
  rcases hc with ⟨h1, r1⟩ | ⟨h1, r1⟩ | ⟨h1, r1⟩ <;>
    rcases hc' with ⟨h2, r2⟩ | ⟨h2, r2⟩ | ⟨h2, r2⟩ <;> omega
theorem card_le_three_of_cover {α : Type*} [DecidableEq α] (L : Finset α) (A B C : α → Prop)
    (hcov : ∀ i ∈ L, A i ∨ B i ∨ C i)
    (hA : ∀ i ∈ L, ∀ j ∈ L, A i → A j → i = j)
    (hB : ∀ i ∈ L, ∀ j ∈ L, B i → B j → i = j)
    (hC : ∀ i ∈ L, ∀ j ∈ L, C i → C j → i = j) : L.card ≤ 3 := by
  classical
  have h1 : (L.filter A).card ≤ 1 := Finset.card_le_one.2 fun i hi j hj =>
    hA i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1 (Finset.mem_filter.1 hi).2
      (Finset.mem_filter.1 hj).2
  have h2 : (L.filter B).card ≤ 1 := Finset.card_le_one.2 fun i hi j hj =>
    hB i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1 (Finset.mem_filter.1 hi).2
      (Finset.mem_filter.1 hj).2
  have h3 : (L.filter C).card ≤ 1 := Finset.card_le_one.2 fun i hi j hj =>
    hC i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1 (Finset.mem_filter.1 hi).2
      (Finset.mem_filter.1 hj).2
  have hsub : L ⊆ L.filter A ∪ L.filter B ∪ L.filter C := by
    intro i hi
    rcases hcov i hi with h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hi, h⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hi, h⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hi, h⟩)
  have h4 := Finset.card_le_card hsub
  have h5 := Finset.card_union_le (L.filter A ∪ L.filter B) (L.filter C)
  have h6 := Finset.card_union_le (L.filter A) (L.filter B)
  omega
theorem leaves_le_three_core {nK : ℕ} (P : Pairing nK) (sgn : Fin nK → ℤ)
    (hfix : ∀ j, P.π j = j ↔ sgn j = 0) (hopp : ∀ j, P.π j ≠ j → sgn j + sgn (P.π j) = 0)
    (e idx : ℕ → Fin nK) (m p nR : ℕ) (hpm : p < m) (hsize : 2 * m + 2 + nR ≤ nK)
    (he_inj : ∀ a b, a < nK → b < nK → e a = e b → a = b)
    (he_surj : ∀ i, ∃ q, q < nK ∧ e q = i)
    (hleaf : ∀ i, P.π i ≠ i → (P.π i).val = (i.val + 1) % nK →
      ∃ b, b < nK ∧ i = idx b ∧ P.π (e b) = e ((b + 1) % nK))
    (hi_up : ∀ t : ℕ, t ≤ p → sgn (e t) = 1)
    (hi_down : ∀ t : ℕ, p < t → t ≤ m → sgn (e t) = -1)
    (sR : ∀ t : ℕ, m < t → t ≤ m + nR → sgn (e t) = -1)
    (lo_last : sgn (e (m + 1 + nR)) = 1 ∨ sgn (e (m + 1 + nR)) = 0)
    (lo_up : ∀ t : ℕ, 0 < t → t < m - p → sgn (e (m + 1 + nR + t)) = 1)
    (lo_down : ∀ t : ℕ, m - p ≤ t → t < m → sgn (e (m + 1 + nR + t)) = -1)
    (lo_first : sgn (e (2 * m + 1 + nR)) = -1 ∨ sgn (e (2 * m + 1 + nR)) = 0)
    (sL : ∀ t : ℕ, 2 * m + 1 + nR < t → t < nK → sgn (e t) = 1)
    (hpeak : ¬ (P.π (e p) = e (p + 1) ∧
      P.π (e (m + 1 + nR + (m - p - 1))) = e (m + 1 + nR + (m - p)))) :
    P.leaves.card ≤ 3 := by
  classical
  have hcls : ∀ t, t < nK →
      (sgn (e t) = 1 ∧ (t ≤ p ∨ (m + 1 + nR ≤ t ∧ t ≤ 2 * m + nR - p) ∨ 2 * m + 1 + nR < t)) ∨
      (sgn (e t) = -1 ∧ ((p < t ∧ t ≤ m + nR) ∨ (2 * m + nR - p < t ∧ t ≤ 2 * m + 1 + nR))) ∨
      (sgn (e t) = 0 ∧ (t = m + 1 + nR ∨ t = 2 * m + 1 + nR)) :=
    layout_sign_class nK m p nR (fun t => sgn (e t)) hpm hi_up hi_down sR lo_last lo_up lo_down
      lo_first sL
  have hchg : ∀ b, b < nK → sgn (e b) ≠ 0 → sgn (e b) + sgn (e ((b + 1) % nK)) = 0 →
      b = p ∨ b = m + nR ∨ b = m + 1 + nR + (m - p - 1) ∨ b = 2 * m + 1 + nR :=
    layout_sign_change nK m p nR (fun t => sgn (e t)) hpm hsize hi_up hi_down sR lo_last lo_up
      lo_down lo_first sL
  have hsucc : ∀ b, b < nK → (b + 1) % nK ≠ b := by
    intro b hb h
    rcases Nat.lt_or_ge (b + 1) nK with h' | h'
    · rw [Nat.mod_eq_of_lt h'] at h
      omega
    · rw [show b + 1 = nK by omega, Nat.mod_self] at h
      omega
  refine card_le_three_of_cover P.leaves
    (fun i => (i = idx p ∧ P.π (e p) = e (p + 1)) ∨
      (i = idx (m + 1 + nR + (m - p - 1)) ∧
        P.π (e (m + 1 + nR + (m - p - 1))) = e (m + 1 + nR + (m - p))))
    (fun i => (P.π i = i ∧ i = e (m + 1 + nR)) ∨
      (i = idx (m + nR) ∧ P.π (e (m + nR)) = e (m + 1 + nR)))
    (fun i => (P.π i = i ∧ i = e (2 * m + 1 + nR)) ∨
      (i = idx (2 * m + 1 + nR) ∧
        P.π (e (2 * m + 1 + nR)) = e ((2 * m + 1 + nR + 1) % nK)))
    ?_ ?_ ?_ ?_
  · intro i hi
    have hi' : P.π i = i ∨ (P.π i).val = (i.val + 1) % nK := by
      simpa [Pairing.leaves] using hi
    by_cases hfx : P.π i = i
    · obtain ⟨q, hq, rfl⟩ := he_surj i
      have h0 : sgn (e q) = 0 := (hfix _).1 hfx
      rcases hcls q hq with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, r⟩
      · omega
      · omega
      · rcases r with rfl | rfl
        · exact Or.inr (Or.inl (Or.inl ⟨hfx, rfl⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨hfx, rfl⟩))
    · have hl := hi'.resolve_left hfx
      obtain ⟨b, hb, rfl, hπb⟩ := hleaf i hfx hl
      have hne : P.π (e b) ≠ e b := by
        rw [hπb]
        intro h
        exact hsucc b hb (he_inj _ _ (Nat.mod_lt _ (by omega)) hb h)
      have h0 : sgn (e b) ≠ 0 := fun h => hne ((hfix _).2 h)
      have hsum : sgn (e b) + sgn (e ((b + 1) % nK)) = 0 := by
        rw [← hπb]
        exact hopp _ hne
      rcases hchg b hb h0 hsum with h | h | h | h
      · rw [h, Nat.mod_eq_of_lt (show p + 1 < nK by omega)] at hπb
        exact Or.inl (Or.inl ⟨by rw [h], hπb⟩)
      · rw [h, Nat.mod_eq_of_lt (show m + nR + 1 < nK by omega),
          show m + nR + 1 = m + 1 + nR by omega] at hπb
        exact Or.inr (Or.inl (Or.inr ⟨by rw [h], hπb⟩))
      · rw [h, Nat.mod_eq_of_lt (show m + 1 + nR + (m - p - 1) + 1 < nK by omega),
          show m + 1 + nR + (m - p - 1) + 1 = m + 1 + nR + (m - p) by omega] at hπb
        exact Or.inl (Or.inr ⟨by rw [h], hπb⟩)
      · rw [h] at hπb
        exact Or.inr (Or.inr (Or.inr ⟨by rw [h], hπb⟩))
  · intro i _ j _ hi hj
    rcases hi with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> rcases hj with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · rfl
    · exact absurd ⟨h1, h2⟩ hpeak
    · exact absurd ⟨h2, h1⟩ hpeak
    · rfl
  · intro i _ j _ hi hj
    have key : ∀ k, P.π k = k → k = e (m + 1 + nR) →
        P.π (e (m + nR)) = e (m + 1 + nR) → False := by
      intro k hfx hk hπ
      subst hk
      have h := congrArg P.π hπ
      rw [P.invol, hfx] at h
      have := he_inj _ _ (by omega) (by omega) h
      omega
    rcases hi with ⟨hf1, rfl⟩ | ⟨rfl, h1⟩ <;> rcases hj with ⟨hf2, rfl⟩ | ⟨rfl, h2⟩
    · rfl
    · exact (key _ hf1 rfl h2).elim
    · exact (key _ hf2 rfl h1).elim
    · rfl
  · intro i _ j _ hi hj
    have key : ∀ k, P.π k = k → k = e (2 * m + 1 + nR) →
        P.π (e (2 * m + 1 + nR)) = e ((2 * m + 1 + nR + 1) % nK) → False := by
      intro k hfx hk hπ
      subst hk
      rw [hfx] at hπ
      exact hsucc _ (by omega) (he_inj _ _ (by omega) (Nat.mod_lt _ (by omega)) hπ).symm
    rcases hi with ⟨hf1, rfl⟩ | ⟨rfl, h1⟩ <;> rcases hj with ⟨hf2, rfl⟩ | ⟨rfl, h2⟩
    · rfl
    · exact (key _ hf1 rfl h2).elim
    · exact (key _ hf2 rfl h1).elim
    · rfl
theorem layout_mod {nK : ℕ} [NeZero nK] (j₀ dir : Fin nK) (t : ℕ) :
    j₀ + ((t % nK : ℕ) : Fin nK) * dir = j₀ + (t : Fin nK) * dir := by
  rw [show ((t % nK : ℕ) : Fin nK) = (t : Fin nK) from Fin.ext (by simp)]
theorem layout_succ {nK : ℕ} [NeZero nK] (j₀ dir : Fin nK) (t : ℕ) :
    j₀ + ((t + 1 : ℕ) : Fin nK) * dir = j₀ + (t : Fin nK) * dir + dir := by
  push_cast
  open Fin.CommRing in ring
theorem layout_inj {nK : ℕ} [NeZero nK] (j₀ dir : Fin nK) (hdir : dir = 1 ∨ dir = -1)
    (a b : ℕ) (ha : a < nK) (hb : b < nK)
    (h : j₀ + (a : Fin nK) * dir = j₀ + (b : Fin nK) * dir) : a = b := by
  have hdd : dir * dir = 1 := by
    rcases hdir with rfl | rfl <;> simp
  have h2 : (a : Fin nK) * dir = (b : Fin nK) * dir := add_left_cancel h
  have h1 : (a : Fin nK) = (b : Fin nK) := by
    calc (a : Fin nK) = (a : Fin nK) * dir * dir := by rw [mul_assoc, hdd, mul_one]
      _ = (b : Fin nK) * dir * dir := by rw [h2]
      _ = (b : Fin nK) := by rw [mul_assoc, hdd, mul_one]
  have h3 := congrArg Fin.val h1
  simp only [Fin.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h3
  exact h3
theorem layout_surj {nK : ℕ} [NeZero nK] (j₀ dir : Fin nK) (hdir : dir = 1 ∨ dir = -1)
    (i : Fin nK) : ∃ q, q < nK ∧ j₀ + (q : Fin nK) * dir = i := by
  have hdd : dir * dir = 1 := by
    rcases hdir with rfl | rfl <;> simp
  refine ⟨((i - j₀) * dir).val, Fin.isLt _, ?_⟩
  rw [Fin.cast_val_eq_self, mul_assoc, hdd, mul_one]
  abel
theorem layout_leaf {nK : ℕ} [NeZero nK] (P : Pairing nK) (j₀ dir : Fin nK)
    (hdir : dir = 1 ∨ dir = -1) (i : Fin nK) (hl : (P.π i).val = (i.val + 1) % nK) :
    ∃ b, b < nK ∧ i = (if dir = 1 then j₀ + (b : Fin nK) * dir
        else j₀ + (((b + 1) % nK : ℕ) : Fin nK) * dir) ∧
      P.π (j₀ + (b : Fin nK) * dir) = j₀ + (((b + 1) % nK : ℕ) : Fin nK) * dir := by
  have hπ : P.π i = i + 1 := by
    apply Fin.ext
    rw [hl, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  obtain ⟨q, hq, hqi⟩ := layout_surj j₀ dir hdir i
  by_cases hd : dir = 1
  · refine ⟨q, hq, by rw [if_pos hd, hqi], ?_⟩
    rw [hqi, hπ, layout_mod, layout_succ, hqi, hd]
  · have hd' : dir = -1 := hdir.resolve_left hd
    have hn : 0 < nK := Nat.pos_of_ne_zero (NeZero.ne nK)
    have hback : j₀ + ((q + nK - 1 : ℕ) : Fin nK) * dir + dir = i := by
      rw [← layout_succ, show q + nK - 1 + 1 = q + nK by omega, ← layout_mod,
        Nat.add_mod_right, layout_mod, hqi]
    have hb1 : j₀ + (((q + nK - 1) % nK : ℕ) : Fin nK) * dir = i + 1 := by
      rw [layout_mod, ← hback, hd']
      abel
    have hb2 : j₀ + ((((q + nK - 1) % nK + 1) % nK : ℕ) : Fin nK) * dir = i := by
      rw [layout_mod, layout_succ, layout_mod, hback]
    refine ⟨(q + nK - 1) % nK, Nat.mod_lt _ hn, ?_, ?_⟩
    · rw [if_neg hd, hb2]
    · rw [hb1, hb2, ← hπ, P.invol]
end GNW.CMap
end

-- === MOD 275: GNW.TorusSixLeaves ===
section
open Equiv Function Fin.NatCast
namespace GNW.CMap
theorem leaves_le_three_of_layout {nK : ℕ} [NeZero nK] (P : Pairing nK) (sgn : Fin nK → ℤ)
    (hfix : ∀ j, P.π j = j ↔ sgn j = 0) (hopp : ∀ j, P.π j ≠ j → sgn j + sgn (P.π j) = 0)
    (j₀ dir : Fin nK) (hdir : dir = 1 ∨ dir = -1) (m p nR : ℕ) (hpm : p < m)
    (hsize : 2 * m + 2 + nR ≤ nK)
    (hi_up : ∀ t : ℕ, t ≤ p → sgn (j₀ + (t : Fin nK) * dir) = 1)
    (hi_down : ∀ t : ℕ, p < t → t ≤ m → sgn (j₀ + (t : Fin nK) * dir) = -1)
    (sR : ∀ t : ℕ, m < t → t ≤ m + nR → sgn (j₀ + (t : Fin nK) * dir) = -1)
    (lo_last : sgn (j₀ + ((m + 1 + nR : ℕ) : Fin nK) * dir) = 1 ∨
      sgn (j₀ + ((m + 1 + nR : ℕ) : Fin nK) * dir) = 0)
    (lo_up : ∀ t : ℕ, 0 < t → t < m - p → sgn (j₀ + ((m + 1 + nR + t : ℕ) : Fin nK) * dir) = 1)
    (lo_down : ∀ t : ℕ, m - p ≤ t → t < m → sgn (j₀ + ((m + 1 + nR + t : ℕ) : Fin nK) * dir) = -1)
    (lo_first : sgn (j₀ + ((2 * m + 1 + nR : ℕ) : Fin nK) * dir) = -1 ∨
      sgn (j₀ + ((2 * m + 1 + nR : ℕ) : Fin nK) * dir) = 0)
    (sL : ∀ t : ℕ, 2 * m + 1 + nR < t → t < nK → sgn (j₀ + (t : Fin nK) * dir) = 1)
    (hpeak : ¬ (P.π (j₀ + (p : Fin nK) * dir) = j₀ + ((p + 1 : ℕ) : Fin nK) * dir ∧
      P.π (j₀ + ((m + 1 + nR + (m - p - 1) : ℕ) : Fin nK) * dir) =
        j₀ + ((m + 1 + nR + (m - p) : ℕ) : Fin nK) * dir)) :
    P.leaves.card ≤ 3 :=
  leaves_le_three_core P sgn hfix hopp (fun t => j₀ + (t : Fin nK) * dir)
    (fun b => if dir = 1 then j₀ + (b : Fin nK) * dir
      else j₀ + (((b + 1) % nK : ℕ) : Fin nK) * dir)
    m p nR hpm hsize (layout_inj j₀ dir hdir) (layout_surj j₀ dir hdir)
    (fun i _ hl => layout_leaf P j₀ dir hdir i hl)
    hi_up hi_down sR lo_last lo_up lo_down lo_first sL hpeak
end GNW.CMap
end

-- === MOD 276: GNW.TorusSixGlue ===
section
open Equiv Function Fin.NatCast
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
namespace CylDisc
variable {CA : CylArc S} (CD : CylDisc CA)
lemma six_qSign_ne_zero {Q : Finset D} {j : Fin (CD.m' + 1)} (h : CD.qSign Q j ≠ 0) :
    (∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j))) ∨
      ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j)) := by
  classical
  by_cases h1 : ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j))
  · exact Or.inl h1
  by_cases h2 : ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j))
  · exact Or.inr h2
  exfalso
  apply h
  unfold qSign
  rw [if_neg h1, if_neg h2]
  norm_num
lemma six_qSign_out {Q : Finset D} (hQ : M.IsFamily Q) {d e : D} (hd : d ∈ Q) (he : e ∈ Q)
    (hde : M.head e = M.vert d) (hne : CA.disc.vert d ≠ CA.disc.vert (M.α e))
    {j : Fin (CD.m' + 1)} (hj : CA.disc.vert d = CA.disc.vert (CD.c (-j))) : CD.qSign Q j = 1 := by
  classical
  have h2 : ¬ ∃ e' ∈ Q, CA.disc.vert (M.α e') = CA.disc.vert (CD.c (-j)) := by
    rintro ⟨e', he', h⟩
    have hv : M.vert (M.α e') = M.vert d := CA.vert_eq_of_disc_vert_eq (h.trans hj.symm)
    have hee : e' = e := hQ.in_unique he' he (hv.trans hde.symm)
    rw [hee] at h
    exact hne (hj.trans h.symm)
  unfold qSign
  rw [if_pos ⟨d, hd, hj⟩, if_neg h2]
  norm_num
lemma six_qSign_in {Q : Finset D} (hQ : M.IsFamily Q) {d e : D} (hd : d ∈ Q) (he : e ∈ Q)
    (hde : M.head e = M.vert d) (hne : CA.disc.vert d ≠ CA.disc.vert (M.α e))
    {j : Fin (CD.m' + 1)} (hj : CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j))) :
    CD.qSign Q j = -1 := by
  classical
  have h1 : ¬ ∃ d' ∈ Q, CA.disc.vert d' = CA.disc.vert (CD.c (-j)) := by
    rintro ⟨d', hd', h⟩
    have hv : M.vert d' = M.vert (M.α e) := CA.vert_eq_of_disc_vert_eq (h.trans hj.symm)
    have hdd : d' = d := hQ.out_unique hd' hd (hv.trans hde)
    rw [hdd] at h
    exact hne (h.trans hj.symm)
  unfold qSign
  rw [if_neg h1, if_pos ⟨e, he, hj⟩]
  norm_num
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem six_hamiltonian_of_disc (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar)
    (ρ : G.RotationSystem) {n : ℕ} {S : ρ.toCMap.VFCurve n} (hS : S.IsSimple)
    (hZ : S.cut.IsSphere) {CA : CylArc S} (CD : CylDisc CA) {Q : Finset G.Dart}
    (hQ : ρ.toCMap.IsFamily Q) (hQ1 : ρ.toCMap.famCycles Q = {Q})
    (hQS : ∀ i, ∃ d ∈ Q, ρ.toCMap.vert d = S.vertex i)
    (hQsplit : ∀ d, CA.Split d → ∃ q ∈ Q, ρ.toCMap.vert q = ρ.toCMap.vert d)
    (hcross : ∀ d ∈ Q, ∀ e ∈ Q, ρ.toCMap.head e = ρ.toCMap.vert d → CA.Split d →
      CA.disc.vert d ≠ CA.disc.vert (ρ.toCMap.α e))
    {P : Pairing (CD.m' + 1)}
    (hlink : (CD.K ρ.toCMap_isSimple hZ).IsLinkage P ((Q ∪ Q.image ρ.toCMap.α).image Sum.inl))
    (hfix : ∀ j, P.π j = j ↔ CD.qSign Q j = 0)
    (hP : ∀ j, CD.qSign Q j = 1 → ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j)) ∧
        ∃ ℓ : ℕ, (∀ i < ℓ, ¬ CA.Split (ρ.toCMap.α ((ρ.toCMap.famNext Q)^[i] d))) ∧
          CA.Split (ρ.toCMap.α ((ρ.toCMap.famNext Q)^[ℓ] d)) ∧
          CA.disc.vert (ρ.toCMap.α ((ρ.toCMap.famNext Q)^[ℓ] d)) = CA.disc.vert (CD.c (-(P.π j))))
    (hnc : P.NonCrossing) (hl : P.leaves.card ≤ 3) : G.IsHamiltonian := by
  classical
  have hc : Injective CD.c := CD.spn_hc
  have hω : (CD.K ρ.toCMap_isSimple hZ).ω = CA.disc.apexVertex CD.m' CD.c := rfl
  have ht : ∀ j : Fin (CD.m' + 1), (CD.K ρ.toCMap_isSimple hZ).t j =
      CA.disc.apexIncl CD.c (CA.disc.vert (CD.c (-j))) := fun j =>
    CA.disc.apexDisc_t (CA.disc_isSimple ρ.toCMap_isSimple) (CA.disc_isSphere hZ) CD.hcv CD.hB
      CD.hseg j
  have hvl : ∀ d : G.Dart, (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d) =
      CA.disc.apexIncl CD.c (CA.disc.vert d) := fun d => CA.disc.addApex_vert_inl hc d
  have hhl : ∀ d : G.Dart, (CA.disc.addApex CD.m' CD.c).head (Sum.inl d) =
      CA.disc.apexIncl CD.c (CA.disc.head d) := fun d => CA.disc.addApex_head_inl hc d
  have hneω : ∀ u, CA.disc.apexIncl CD.c u ≠ (CD.K ρ.toCMap_isSimple hZ).ω := fun u => by
    rw [hω]; exact CA.disc.apexIncl_ne_apexVertex hc u
  have hinl : ∀ w, w ≠ (CD.K ρ.toCMap_isSimple hZ).ω →
      ∃ e : G.Dart, w = (CA.disc.addApex CD.m' CD.c).vert (Sum.inl e) := by
    intro w hw
    rcases CA.disc.eq_apexVertex_or_apexIncl hc w with h | ⟨u, rfl⟩
    · exact absurd (h.trans hω.symm) hw
    · obtain ⟨e, rfl⟩ := CA.disc.vert_surjective u
      exact ⟨e, (hvl e).symm⟩
  have hdisc : ∀ e : G.Dart, (CD.K ρ.toCMap_isSimple hZ).IsDiscDart (Sum.inl e) := fun e => by
    show _ ∧ _
    exact ⟨by rw [hvl]; exact hneω _, by rw [hhl]; exact hneω _⟩
  have hdd : ∀ x, (CD.K ρ.toCMap_isSimple hZ).IsDiscDart x → ∃ e : G.Dart, x = Sum.inl e := by
    rintro (d | ⟨i, _ | _⟩) ⟨h1, h2⟩
    · exact ⟨d, rfl⟩
    · exact absurd (CA.disc.addApex_head_inr_false i) h2
    · exact absurd (CA.disc.addApex_vert_inr_true i) h1
  have hpt : ∀ j : Fin (CD.m' + 1),
      CD.spnProj ((CD.K ρ.toCMap_isSimple hZ).t j) = (CD.c (-j)).fst := by
    intro j
    rw [ht j, ← hvl]
    exact CD.spnProj_vert_inl _
  have hpv : ∀ i j : Fin (CD.m' + 1), CD.spnProj ((CD.K ρ.toCMap_isSimple hZ).t i) =
      CD.spnProj ((CD.K ρ.toCMap_isSimple hZ).t j) ↔
      ρ.toCMap.vert (CD.c (-i)) = ρ.toCMap.vert (CD.c (-j)) := by
    intro i j
    rw [hpt, hpt, ρ.vert_eq_vert_iff]
  have hedge : ∀ d, (CD.K ρ.toCMap_isSimple hZ).IsDiscDart d →
      G.Adj (CD.spnProj ((CA.disc.addApex CD.m' CD.c).vert d))
        (CD.spnProj ((CA.disc.addApex CD.m' CD.c).head d)) := by
    intro d hd
    obtain ⟨e, rfl⟩ := hdd d hd
    rw [CD.spnProj_vert_inl, CD.spnProj_head_inl]
    exact e.adj
  have hin : ∀ x ∈ Q, CA.Split x → ∃ e ∈ Q, ρ.toCMap.head e = ρ.toCMap.vert x ∧
      CA.disc.vert x ≠ CA.disc.vert (ρ.toCMap.α e) := by
    intro x hx hsx
    obtain ⟨e, he, hde⟩ := (hQ.exists_head_iff (ρ.toCMap.vert x)).2 ⟨x, hx, rfl⟩
    exact ⟨e, he, hde, hcross x hx e he hde hsx⟩
  have hdeg : ∀ i : Fin (CD.m' + 1), (Finset.univ.filter fun j : Fin (CD.m' + 1) =>
      CD.spnProj ((CD.K ρ.toCMap_isSimple hZ).t j) =
        CD.spnProj ((CD.K ρ.toCMap_isSimple hZ).t i) ∧ P.π j ≠ j).card = 2 := by
    intro i
    obtain ⟨d, hd, hdx⟩ := hQsplit _ (CD.term_split (-i))
    have hsd : CA.Split d := (CA.split_iff_of_vert_eq hdx).2 (CD.term_split (-i))
    obtain ⟨e, he, hde, hne⟩ := hin d hd hsd
    have hse : CA.Split (ρ.toCMap.α e) :=
      (CA.split_iff_of_vert_eq (d := ρ.toCMap.α e) (d' := d) hde).2 hsd
    obtain ⟨jd, hjd⟩ := CD.split d hsd
    obtain ⟨je, hje⟩ := CD.split _ hse
    have hqd : CD.qSign Q jd = 1 := CD.six_qSign_out hQ hd he hde hne hjd
    have hqe : CD.qSign Q je = -1 := CD.six_qSign_in hQ hd he hde hne hje
    have hvd : ρ.toCMap.vert (CD.c (-jd)) = ρ.toCMap.vert (CD.c (-i)) :=
      (CA.vert_eq_of_disc_vert_eq hjd.symm).trans hdx
    have hve0 : ρ.toCMap.vert (CD.c (-je)) = ρ.toCMap.vert (ρ.toCMap.α e) :=
      CA.vert_eq_of_disc_vert_eq hje.symm
    have hve : ρ.toCMap.vert (CD.c (-je)) = ρ.toCMap.vert (CD.c (-i)) :=
      (hve0.trans hde).trans hdx
    have hne' : jd ≠ je := by
      rintro rfl
      exact hne (hjd.trans hje.symm)
    rw [Finset.card_eq_two]
    refine ⟨jd, je, hne', Finset.ext fun j => ⟨fun hj => ?_, fun hj => ?_⟩⟩
    · obtain ⟨-, hp, hπ⟩ := Finset.mem_filter.1 hj
      have hv : ρ.toCMap.vert (CD.c (-j)) = ρ.toCMap.vert d := ((hpv j i).1 hp).trans hdx.symm
      have hq : CD.qSign Q j ≠ 0 := fun h0 => hπ ((hfix j).2 h0)
      rcases CD.six_qSign_ne_zero hq with ⟨d', hd', h⟩ | ⟨e', he', h⟩
      · have hdd' : d' = d := hQ.out_unique hd' hd ((CA.vert_eq_of_disc_vert_eq h).trans hv)
        rw [hdd'] at h
        have : j = jd := neg_injective (CD.hcv (h.symm.trans hjd))
        rw [this]
        exact Finset.mem_insert_self _ _
      · have hv0 : ρ.toCMap.vert (ρ.toCMap.α e') = ρ.toCMap.vert d :=
          (CA.vert_eq_of_disc_vert_eq h).trans hv
        have hee : e' = e := hQ.in_unique he' he (hv0.trans hde.symm)
        rw [hee] at h
        have : j = je := neg_injective (CD.hcv (h.symm.trans hje))
        rw [this]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.1 hj with hj | hj
      · rw [hj]
        refine ⟨(hpv _ _).2 hvd, fun h => ?_⟩
        rw [(hfix _).1 h] at hqd
        norm_num at hqd
      · rw [Finset.mem_singleton.1 hj]
        refine ⟨(hpv _ _).2 hve, fun h => ?_⟩
        rw [(hfix _).1 h] at hqe
        norm_num at hqe
  obtain ⟨F', hF', hT'⟩ := (CD.K ρ.toCMap_isSimple hZ).lemma1 P hnc hl _ hlink
  have hspan : (CD.K ρ.toCMap_isSimple hZ).Spans F' := by
    refine Disc.spans_of_fourConn_nonplanar (CD.K ρ.toCMap_isSimple hZ) G h4 hnp P F' hF' hT'
      CD.spnProj hedge ?_ ?_
    ·
      intro v hv hsel
      obtain ⟨d, rfl⟩ := hinl v hv
      have hns : ¬ CA.Split d := by
        intro hd
        obtain ⟨j, hj⟩ := CD.split d hd
        exact hsel (Or.inr ⟨j, by rw [ht j, hvl, hj]⟩)
      refine ⟨fun w hw hp => ?_, fun u hu => ?_⟩
      · obtain ⟨e, rfl⟩ := hinl w hw
        rw [CD.spnProj_vert_inl, CD.spnProj_vert_inl] at hp
        have h1 : ρ.toCMap.vert d = ρ.toCMap.vert e := (ρ.vert_eq_vert_iff d e).2 hp.symm
        rw [hvl, hvl, CA.disc_vert_eq_of_not_split hns h1]
      · rw [CD.spnProj_vert_inl] at hu
        let e : G.Dart := ⟨(d.fst, u), hu⟩
        have h1 : ρ.toCMap.vert d = ρ.toCMap.vert e := (ρ.vert_eq_vert_iff d e).2 rfl
        refine ⟨Sum.inl e, ?_, hdisc e, CD.spnProj_head_inl e⟩
        rw [hvl, hvl, CA.disc_vert_eq_of_not_split hns h1]
    ·
      obtain ⟨j1, j2, hj12, hj⟩ := Finset.card_eq_two.1 (hdeg (0 : Fin (CD.m' + 1)))
      have hm1 : j1 ∈ (Finset.univ.filter fun j : Fin (CD.m' + 1) =>
          CD.spnProj ((CD.K ρ.toCMap_isSimple hZ).t j) =
            CD.spnProj ((CD.K ρ.toCMap_isSimple hZ).t (0 : Fin (CD.m' + 1))) ∧ P.π j ≠ j) := by
        rw [hj]; exact Finset.mem_insert_self _ _
      have hm2 : j2 ∈ (Finset.univ.filter fun j : Fin (CD.m' + 1) =>
          CD.spnProj ((CD.K ρ.toCMap_isSimple hZ).t j) =
            CD.spnProj ((CD.K ρ.toCMap_isSimple hZ).t (0 : Fin (CD.m' + 1))) ∧ P.π j ≠ j) := by
        rw [hj]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      obtain ⟨-, hp1, hπ1⟩ := Finset.mem_filter.1 hm1
      obtain ⟨-, hp2, hπ2⟩ := Finset.mem_filter.1 hm2
      have hdegF : ∀ i, P.π i ≠ i → ∃ e : G.Dart, Sum.inl e ∈ F' ∧
          CA.disc.vert e = CA.disc.vert (CD.c (-i)) := by
        intro i hi
        have h1 : (CA.disc.addApex CD.m' CD.c).degIn F' ((CD.K ρ.toCMap_isSimple hZ).t i) = 1 := by
          have h0 := hF'.deg_t i
          split_ifs at h0 with h
          · exact absurd h hi
          · exact h0
        have h2 : 0 < (CA.disc.addApex CD.m' CD.c).degIn F' ((CD.K ρ.toCMap_isSimple hZ).t i) := by
          rw [h1]; exact one_pos
        unfold CMap.degIn at h2
        obtain ⟨x, hx⟩ := Finset.card_pos.1 h2
        rw [Finset.mem_filter] at hx
        obtain ⟨hxF, hxv⟩ := hx
        rcases x with e | ⟨k, _ | _⟩
        · refine ⟨e, hxF, ?_⟩
          rw [ht i, hvl] at hxv
          exact CA.disc.apexIncl_injective hc hxv
        · exact absurd (CA.disc.addApex_head_inr_false k) (hF'.avoid _ (hF'.α_mem _ hxF))
        · exact absurd (CA.disc.addApex_vert_inr_true k) (hF'.avoid _ hxF)
      obtain ⟨e1, he1F, he1⟩ := hdegF j1 hπ1
      obtain ⟨e2, he2F, he2⟩ := hdegF j2 hπ2
      have hv12 : ρ.toCMap.vert (CD.c (-j1)) = ρ.toCMap.vert (CD.c (-j2)) :=
        ((hpv j1 _).1 hp1).trans ((hpv j2 _).1 hp2).symm
      have hfst : e1.fst = e2.fst := (ρ.vert_eq_vert_iff e1 e2).1
        ((CA.vert_eq_of_disc_vert_eq he1).trans (hv12.trans (CA.vert_eq_of_disc_vert_eq he2).symm))
      have hne : e1 ≠ e2 := by
        rintro rfl
        exact hj12 (neg_injective (CD.hcv (he1.symm.trans he2)))
      have hsnd : e1.snd ≠ e2.snd := fun h => hne (SimpleGraph.Dart.ext _ _ (Prod.ext hfst h))
      have hselh : ∀ e : G.Dart, Sum.inl e ∈ F' →
          (CD.K ρ.toCMap_isSimple hZ).Sel F' ((CA.disc.addApex CD.m' CD.c).head (Sum.inl e)) := by
        intro e he
        refine Or.inl ?_
        unfold CMap.degIn
        rw [← Nat.pos_iff_ne_zero, Finset.card_pos]
        exact ⟨_, Finset.mem_filter.2 ⟨hF'.α_mem _ he, rfl⟩⟩
      refine ⟨(CA.disc.addApex CD.m' CD.c).vert (Sum.inl e1),
        (CA.disc.addApex CD.m' CD.c).head (Sum.inl e1),
        (CA.disc.addApex CD.m' CD.c).head (Sum.inl e2), (hdisc e1).1, (hdisc e1).2, (hdisc e2).2,
        Or.inr ⟨j1, by rw [ht j1, hvl, he1]⟩, hselh e1 he1F, hselh e2 he2F, ?_, ?_, ?_⟩
      · rw [CD.spnProj_vert_inl, CD.spnProj_head_inl]
        exact e1.adj.ne
      · rw [CD.spnProj_head_inl, CD.spnProj_head_inl]
        exact hsnd
      · rw [CD.spnProj_vert_inl, CD.spnProj_head_inl, hfst]
        exact e2.adj.ne
  have hconn' : ∀ a b : Fin (CD.m' + 1), Relation.ReflTransGen
      (fun a b => P.π a = b ∨ ρ.toCMap.vert (CD.c (-a)) = ρ.toCMap.vert (CD.c (-b))) a b := by
    set R : Fin (CD.m' + 1) → Fin (CD.m' + 1) → Prop :=
      fun a b => P.π a = b ∨ ρ.toCMap.vert (CD.c (-a)) = ρ.toCMap.vert (CD.c (-b)) with hR
    have hRs : ∀ a b, R a b → R b a := by
      rintro a b (h | h)
      · left; rw [← h, P.invol]
      · right; exact h.symm
    have hsym : ∀ a b, Relation.ReflTransGen R a b → Relation.ReflTransGen R b a := by
      intro a b h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hst ih => exact Relation.ReflTransGen.head (hRs _ _ hst) ih
    obtain ⟨d0, hd0Q, hd0v⟩ := hQS 0
    have hs0 : CA.Split d0 := Or.inl ⟨0, hd0v⟩
    obtain ⟨a0, ha0⟩ := CD.split d0 hs0
    have hgood : ∀ (x : G.Dart) (j : Fin (CD.m' + 1)),
        ρ.toCMap.vert (CD.c (-j)) = ρ.toCMap.vert x → Relation.ReflTransGen R j a0 →
        ∀ j', ρ.toCMap.vert (CD.c (-j')) = ρ.toCMap.vert x → Relation.ReflTransGen R j' a0 := by
      intro x j hj hr j' hj'
      exact Relation.ReflTransGen.head (Or.inr (hj'.trans hj.symm)) hr
    have hg0 : ∀ j', ρ.toCMap.vert (CD.c (-j')) = ρ.toCMap.vert d0 →
        Relation.ReflTransGen R j' a0 :=
      hgood d0 a0 (CA.vert_eq_of_disc_vert_eq ha0.symm) Relation.ReflTransGen.refl
    have hstep : ∀ x ∈ Q, CA.Split x → ∃ ℓ : ℕ,
        (∀ i < ℓ, ¬ CA.Split ((ρ.toCMap.famNext Q)^[i + 1] x)) ∧
        CA.Split ((ρ.toCMap.famNext Q)^[ℓ + 1] x) ∧
        ((∀ j', ρ.toCMap.vert (CD.c (-j')) = ρ.toCMap.vert x → Relation.ReflTransGen R j' a0) →
          ∀ j', ρ.toCMap.vert (CD.c (-j')) = ρ.toCMap.vert ((ρ.toCMap.famNext Q)^[ℓ + 1] x) →
            Relation.ReflTransGen R j' a0) := by
      intro x hx hsx
      obtain ⟨e, he, hde, hne⟩ := hin x hx hsx
      obtain ⟨j, hj⟩ := CD.split x hsx
      have hq : CD.qSign Q j = 1 := CD.six_qSign_out hQ hx he hde hne hj
      obtain ⟨d', hd', hd'j, ℓ, h1, h2, h3⟩ := hP j hq
      have hd'x : d' = x :=
        hQ.out_unique hd' hx (CA.vert_eq_of_disc_vert_eq (hd'j.trans hj.symm))
      rw [hd'x] at h1 h2 h3
      have hit : ∀ i, ρ.toCMap.vert ((ρ.toCMap.famNext Q)^[i + 1] x) =
          ρ.toCMap.vert (ρ.toCMap.α ((ρ.toCMap.famNext Q)^[i] x)) := by
        intro i
        rw [Function.iterate_succ_apply']
        exact hQ.vert_famNext (hQ.famNext_iterate_mem hx i)
      refine ⟨ℓ, fun i hi => ?_, ?_, fun hg => ?_⟩
      · rw [CA.split_iff_of_vert_eq (hit i)]; exact h1 i hi
      · rw [CA.split_iff_of_vert_eq (hit ℓ)]; exact h2
      · refine hgood _ (P.π j) ?_ ?_
        · exact (CA.vert_eq_of_disc_vert_eq h3.symm).trans (hit ℓ).symm
        · exact Relation.ReflTransGen.head (Or.inl (P.invol j))
            (hg j (CA.vert_eq_of_disc_vert_eq hj.symm))
    have hT : ∀ k : ℕ, ∃ k' ≤ k, CA.Split ((ρ.toCMap.famNext Q)^[k'] d0) ∧
        (∀ j', ρ.toCMap.vert (CD.c (-j')) = ρ.toCMap.vert ((ρ.toCMap.famNext Q)^[k'] d0) →
          Relation.ReflTransGen R j' a0) ∧
        ∀ i, k' < i → i ≤ k → ¬ CA.Split ((ρ.toCMap.famNext Q)^[i] d0) := by
      intro k
      induction k with
      | zero => exact ⟨0, le_rfl, hs0, hg0, fun i h1 h2 => absurd h2 (by omega)⟩
      | succ k ih =>
        obtain ⟨k', hk', hs', hg', hns⟩ := ih
        by_cases hsk : CA.Split ((ρ.toCMap.famNext Q)^[k + 1] d0)
        · obtain ⟨ℓ, h1, h2, h3⟩ := hstep _ (hQ.famNext_iterate_mem hd0Q k') hs'
          have hadd : ∀ i, (ρ.toCMap.famNext Q)^[i] ((ρ.toCMap.famNext Q)^[k'] d0) =
              (ρ.toCMap.famNext Q)^[i + k'] d0 := fun i =>
            (Function.iterate_add_apply (ρ.toCMap.famNext Q) i k' d0).symm
          have hℓ : ℓ + 1 + k' = k + 1 := by
            rcases lt_trichotomy (ℓ + 1 + k') (k + 1) with h | h | h
            · exfalso
              have := hns (ℓ + 1 + k') (by omega) (by omega)
              rw [← hadd] at this
              exact this h2
            · exact h
            · exfalso
              have := h1 (k - k') (by omega)
              rw [hadd, show k - k' + 1 + k' = k + 1 by omega] at this
              exact this hsk
          refine ⟨k + 1, le_rfl, hsk, ?_, fun i h1 h2 => absurd h2 (by omega)⟩
          have := h3 hg'
          rwa [hadd, hℓ] at this
        · refine ⟨k', by omega, hs', hg', fun i hi1 hi2 => ?_⟩
          rcases Nat.lt_or_ge i (k + 1) with h | h
          · exact hns i hi1 (by omega)
          · rw [show i = k + 1 by omega]; exact hsk
    have hcyc : ρ.toCMap.IsCyc Q := ⟨hQ, ⟨d0, hd0Q⟩, hQ1⟩
    have hall : ∀ a, Relation.ReflTransGen R a a0 := by
      intro a
      obtain ⟨q, hq, hqv⟩ := hQsplit _ (CD.term_split (-a))
      obtain ⟨k, hk⟩ := hcyc.exists_iterate hd0Q hq
      obtain ⟨k', hk', -, hg', hns⟩ := hT k
      have hsq : CA.Split q := (CA.split_iff_of_vert_eq hqv).2 (CD.term_split (-a))
      have hkk : k' = k := by
        by_contra hne
        exact hns k (by omega) le_rfl (by rw [hk]; exact hsq)
      rw [hkk, hk] at hg'
      exact hg' a hqv.symm
    intro a b
    exact (hall a).trans (hsym _ _ (hall b))
  have hconnG : G.Connected := h4.connected (by norm_num)
  have hcard : 2 ≤ Nat.card V := by
    have h1 := h4.one_lt_card (by norm_num)
    rw [ENat.card_eq_coe_natCard V] at h1
    exact_mod_cast h1
  refine Disc.isHamiltonian_of_glue (CD.K ρ.toCMap_isSimple hZ) G CD.spnProj P F' hF' hspan
    hedge ?_ ?_ ?_ hdeg ?_
  ·
    intro d d' hd hd' h1 h2
    obtain ⟨e, rfl⟩ := hdd d hd
    obtain ⟨e', rfl⟩ := hdd d' hd'
    rw [CD.spnProj_vert_inl, CD.spnProj_vert_inl] at h1
    rw [CD.spnProj_head_inl, CD.spnProj_head_inl] at h2
    exact congrArg Sum.inl (SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2))
  ·
    intro x
    obtain ⟨w, hw⟩ := hconnG.exists_adj_of_two_le_card hcard x
    refine ⟨(CA.disc.addApex CD.m' CD.c).vert (Sum.inl ⟨(x, w), hw⟩), ?_, rfl⟩
    rw [hvl]
    exact hneω _
  ·
    intro v w hv hw hvw hp
    obtain ⟨d, rfl⟩ := hinl v hv
    obtain ⟨e, rfl⟩ := hinl w hw
    rw [CD.spnProj_vert_inl, CD.spnProj_vert_inl] at hp
    have h1 : ρ.toCMap.vert d = ρ.toCMap.vert e := (ρ.vert_eq_vert_iff d e).2 hp
    by_cases hs : CA.Split d
    · obtain ⟨j, hj⟩ := CD.split d hs
      exact ⟨j, (hvl d).trans ((congrArg (CA.disc.apexIncl CD.c) hj).trans (ht j).symm)⟩
    · exact (hvw (by rw [hvl, hvl, CA.disc_vert_eq_of_not_split hs h1])).elim
  ·
    intro a b
    have hab := hconn' a b
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hst ih =>
      rename_i y z _
      refine ih.tail ?_
      rcases hst with h | h
      · exact Or.inl h
      · exact Or.inr ((hpv y z).2 h)
end CylDisc
end GNW.CMap
end

-- === MOD 277: GNW.TorusSixDisc ===
section
open Equiv Function
end

-- === MOD 278: GNW.TorusSixArcFace ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
namespace SixData
variable {E : SixData τ}
namespace ArcCtx
variable (C : E.ArcCtx)
include C
lemma q_α {q : D × ℤ × ℤ} (hq : q.1 ∈ C.Q) :
    C.hQ (τ.sface E.S (τ.cover.α q)).1 = C.hQ (τ.sface E.S q).1 + 1 := by
  obtain ⟨d, z⟩ := q
  have hd : d ∈ C.Q := hq
  have h : C.hQ (τ.cover.cornerFace (M.σ (M.σ.symm d), z)) =
      C.hQ (τ.cover.cornerFace (M.σ.symm d, z)) + M.flow C.Q (M.σ (M.σ.symm d)) :=
    C.hQh.rot (M.σ.symm d, z)
  rw [Equiv.apply_symm_apply] at h
  have e1 : τ.cover.cornerFace (d, z) = (τ.sface E.S (τ.cover.α (d, z))).1 :=
    τ.cover.cornerFace_eq (d, z)
  have e2 : τ.cover.cornerFace (M.σ.symm d, z) = (τ.sface E.S (d, z)).1 := by
    show τ.cover.face (M.σ (M.σ.symm d), z) = τ.cover.face (d, z)
    rw [Equiv.apply_symm_apply]
  have e3 : M.flow C.Q d = 1 := by
    simp [CMap.flow, hd, C.hQf.α_not_mem d hd]
  rw [e1, e2, e3] at h
  exact h
lemma avail_start {r : D × ℤ × ℤ} (hr : τ.InStripD E.S r) {i : Fin (E.n + 1)}
    (hi : r.1 ∈ E.S.sector i) (hrQ : r.1 ∈ C.Q)
    (hP : τ.gR E.S E.a (τ.sface E.S (τ.cover.α r)) = τ.hR E.S E.a (τ.sface E.S (τ.cover.α r))) :
    ∃ (F X₁ : τ.SFace E.S) (u : D × ℤ × ℤ), τ.InStrip E.S F ∧
      τ.gR E.S E.a F = τ.fL E.S F ∧ C.hQ F.1 = τ.fL E.S F ∧ τ.AtV E.S F u ∧ τ.AtV E.S X₁ u ∧
      τ.fL E.S X₁ = τ.fL E.S F - 1 ∧ ∀ Y, τ.AtV E.S Y u → τ.fL E.S F ≤ τ.gR E.S E.a Y := by
  obtain ⟨k, hscf, -, hv⟩ := C.lcopy_vals hr hi
  have hHu : τ.AtV E.S (τ.sface E.S (τ.cover.α r)) r := ⟨r, sameSV_refl r, Or.inr rfl⟩
  have hLu : τ.AtV E.S (τ.sface E.S r) r := atV_sface r
  have hX : τ.AtV E.S (τ.lGap E.S k) r := by
    have h1 : τ.AtV E.S (τ.scf E.S (E.S.outC i, r.2)) (E.S.outC i, r.2) := atV_scf _
    rw [hscf] at h1
    exact AtV.congr (u := (E.S.outC i, r.2))
      (sameSV_of_cut_vert rfl ((VFCurve.cut_vert_eq_outC_iff E.hS i r.1).2 hi).symm) h1
  obtain ⟨hfH, hgH, hqH⟩ := hv _ hHu
  obtain ⟨-, -, hqL⟩ := hv _ hLu
  have hα := C.q_α hrQ
  have hlev := (C.hQlev r hrQ (hr.inStrip E.hS)).2
  have hmin := min_le_left (τ.fL E.S (τ.sface E.S (τ.cover.α r)))
    (τ.gR E.S E.a (τ.sface E.S (τ.cover.α r)))
  change τ.gR E.S E.a _ = min _ _ at hP
  change min _ _ = _ at hlev
  rw [← hP] at hlev hmin
  have hq1 : C.hQ (τ.sface E.S (τ.cover.α r)).1 = k + 1 := by
    rcases hqH with h | h <;> rcases hqL with h' | h' <;> omega
  have hf : τ.fL E.S (τ.sface E.S (τ.cover.α r)) = k + 1 := by
    rcases hfH with h | h <;> omega
  refine ⟨τ.sface E.S (τ.cover.α r), τ.lGap E.S k, r, hr.α.inStrip E.hS, by omega, by omega, hHu,
    hX, ?_, fun Y hY => ?_⟩
  · rw [C.f_lGap]; omega
  · have := (hv Y hY).2.1
    omega
lemma avail_stop {r : D × ℤ × ℤ} (hr : τ.InStripD E.S r) (hrQ : r.1 ∈ C.Q) {i : Fin (E.n + 1)}
    (hi : M.head r.1 = E.S.vertex i) :
    τ.gR E.S E.a (τ.sface E.S (τ.cover.α r)) = τ.hR E.S E.a (τ.sface E.S (τ.cover.α r)) := by
  have hn : (τ.cover.α r).1 ∉ E.S.sector i :=
    (C.hQf.of_flow_sum_one (K := E.S.sector i) (v := E.S.vertex i)
      (fun d hd => VFCurve.mem_sector_vert hd) (C.hQpos i)).2 _ hrQ hi
  have hv' : M.vert (τ.cover.α r).1 = E.S.vertex i := hi
  obtain ⟨k, -, -, hv⟩ := C.rcopy_vals hr.α hv' hn
  obtain ⟨hg, hf, -⟩ := hv _ (atV_sface (τ.cover.α r))
  have hle : τ.gR E.S E.a (τ.sface E.S (τ.cover.α r)) ≤ τ.fL E.S (τ.sface E.S (τ.cover.α r)) := by
    rcases hg with h | h <;> omega
  show _ = min _ _
  rw [min_eq_right hle]
lemma avail_step {a u : D × ℤ × ℤ} (ha : τ.InStripD E.S a) (haQ : a.1 ∈ C.Q)
    (hu : τ.InStripD E.S u) (huQ : u.1 ∈ C.Q) (hau : SameSV E.S (τ.cover.α a) u)
    (hPa : τ.gR E.S E.a (τ.sface E.S (τ.cover.α a)) ≠ τ.hR E.S E.a (τ.sface E.S (τ.cover.α a)))
    (hPu : τ.gR E.S E.a (τ.sface E.S (τ.cover.α u)) = τ.hR E.S E.a (τ.sface E.S (τ.cover.α u))) :
    ∃ (F X₁ : τ.SFace E.S) (u : D × ℤ × ℤ), τ.InStrip E.S F ∧
      τ.gR E.S E.a F = τ.fL E.S F ∧ C.hQ F.1 = τ.fL E.S F ∧ τ.AtV E.S F u ∧ τ.AtV E.S X₁ u ∧
      τ.fL E.S X₁ = τ.fL E.S F - 1 ∧ ∀ Y, τ.AtV E.S Y u → τ.fL E.S F ≤ τ.gR E.S E.a Y := by
  have hH'u : τ.AtV E.S (τ.sface E.S (τ.cover.α a)) u := AtV.congr hau (atV_sface _)
  have hL'u : τ.AtV E.S (τ.sface E.S a) u := AtV.congr hau (atV_sface_α a)
  have hHu : τ.AtV E.S (τ.sface E.S (τ.cover.α u)) u := ⟨u, sameSV_refl u, Or.inr rfl⟩
  have hH's : τ.InStrip E.S (τ.sface E.S (τ.cover.α a)) := ha.α.inStrip E.hS
  have hL's : τ.InStrip E.S (τ.sface E.S a) := ha.inStrip E.hS
  obtain ⟨hlevL, hlevH⟩ := C.hQlev a haQ hL's
  have hlevU := (C.hQlev u huQ (hu.inStrip E.hS)).2
  have hα := C.q_α haQ
  have hfg : τ.fL E.S (τ.sface E.S (τ.cover.α a)) < τ.gR E.S E.a (τ.sface E.S (τ.cover.α a)) := by
    by_contra hc
    push_neg at hc
    exact hPa (min_eq_right hc).symm
  have hhH' : τ.hR E.S E.a (τ.sface E.S (τ.cover.α a)) = τ.fL E.S (τ.sface E.S (τ.cover.α a)) :=
    min_eq_left hfg.le
  rw [hhH'] at hlevH
  have hgY : ∀ Y, τ.AtV E.S Y u → τ.fL E.S (τ.sface E.S (τ.cover.α a)) ≤ τ.gR E.S E.a Y := by
    intro Y hY
    obtain ⟨h1, h2⟩ := abs_le.1 (C.g_atV hH's hH'u hY)
    omega
  have hL' : τ.fL E.S (τ.sface E.S a) = τ.fL E.S (τ.sface E.S (τ.cover.α a)) - 1 := by
    have hgL := hgY _ hL'u
    change min (τ.fL E.S (τ.sface E.S a)) (τ.gR E.S E.a (τ.sface E.S a)) = _ at hlevL
    rcases min_choice (τ.fL E.S (τ.sface E.S a)) (τ.gR E.S E.a (τ.sface E.S a)) with h | h <;>
      rw [h] at hlevL <;> omega
  have hgH := hgY _ hHu
  obtain ⟨hf1, hf2⟩ := abs_le.1 (C.f_atV hL's hL'u hHu)
  have hmH := min_le_left (τ.fL E.S (τ.sface E.S (τ.cover.α u)))
    (τ.gR E.S E.a (τ.sface E.S (τ.cover.α u)))
  change _ = min _ _ at hPu
  change min _ _ = _ at hlevU
  rw [← hPu] at hmH hlevU
  refine ⟨τ.sface E.S (τ.cover.α u), τ.sface E.S a, u, hu.α.inStrip E.hS, by omega, by omega, hHu,
    hL'u, by omega, fun Y hY => ?_⟩
  have := hgY Y hY
  omega
theorem exists_avail : ∃ (F X₁ : τ.SFace E.S) (u : D × ℤ × ℤ), τ.InStrip E.S F ∧
    τ.gR E.S E.a F = τ.fL E.S F ∧ C.hQ F.1 = τ.fL E.S F ∧ τ.AtV E.S F u ∧ τ.AtV E.S X₁ u ∧
    τ.fL E.S X₁ = τ.fL E.S F - 1 ∧ ∀ Y, τ.AtV E.S Y u → τ.fL E.S F ≤ τ.gR E.S E.a Y := by
  obtain ⟨o₀, ho₀s, ho₀Q⟩ : ∃ o ∈ E.S.sector (sIdx E.n 0), o ∈ C.Q := by
    by_contra hcon
    push_neg at hcon
    have h1 : ∑ d ∈ E.S.sector (sIdx E.n 0), M.flow C.Q d = 1 := C.hQpos (sIdx E.n 0)
    have h2 : ∑ d ∈ E.S.sector (sIdx E.n 0), M.flow C.Q d ≤
        ∑ d ∈ E.S.sector (sIdx E.n 0), (0 : ℤ) :=
      Finset.sum_le_sum fun d hd => by
        have hd' := hcon d hd
        unfold CMap.flow
        split_ifs <;> simp_all
    rw [Finset.sum_const_zero] at h2
    omega
  obtain ⟨p, hp0, hpS⟩ : ∃ p : ℕ → D × ℤ × ℤ, p 0 = (o₀, τ.sPos E.S 0) ∧
      ∀ k, p (k + 1) = (M.famNext C.Q (p k).1, (τ.cover.α (p k)).2) :=
    ⟨fun k => (fun q : D × ℤ × ℤ => (M.famNext C.Q q.1, (τ.cover.α q).2))^[k]
      (o₀, τ.sPos E.S 0), rfl, fun k => Function.iterate_succ_apply' _ _ _⟩
  have hpQ : ∀ k, (p k).1 ∈ C.Q := by
    intro k
    induction k with
    | zero => rw [hp0]; exact ho₀Q
    | succ k ih => rw [hpS]; exact C.hQf.famNext_mem ih
  have hp1 : ∀ k, (p k).1 = (M.famNext C.Q)^[k] o₀ := by
    intro k
    induction k with
    | zero => rw [hp0]; rfl
    | succ k ih => rw [hpS, Function.iterate_succ_apply', ← ih]
  have hex : ∃ k, ∃ i, M.head (p k).1 = E.S.vertex i := by
    obtain ⟨N, hN0, hN⟩ := C.hQf.famNext_exists_period
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    refine ⟨N', sIdx E.n 0, ?_⟩
    have h1 := hN o₀ ho₀Q
    rw [Function.iterate_succ_apply', ← hp1] at h1
    rw [← C.hQf.vert_famNext (hpQ N'), h1]
    exact VFCurve.mem_sector_vert ho₀s
  obtain ⟨K, ⟨iK, hiK⟩, hKmin⟩ : ∃ K, (∃ i, M.head (p K).1 = E.S.vertex i) ∧
      ∀ j < K, ¬ ∃ i, M.head (p j).1 = E.S.vertex i := by
    classical
    exact ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  have hstep : ∀ j < K, SameSV E.S (τ.cover.α (p j)) (p (j + 1)) := by
    intro j hj
    have hn : ∀ i, M.vert (M.α (p j).1) ≠ E.S.vertex i := fun i h => hKmin j hj ⟨i, h⟩
    rw [hpS]
    exact sameSV_of_cut_vert rfl
      ((VFCurve.cut_vert_eq_iff_of_not hn _).2 (C.hQf.vert_famNext (hpQ j)).symm)
  have hD0 : τ.InStripD E.S (p 0) := by
    have h0 : τ.InStripD E.S (τ.sBase E.S) := Relation.ReflTransGen.refl
    have h1 : τ.InStripD E.S (τ.cover.α (τ.cover.α (E.S.outC (sIdx E.n 0), τ.sPos E.S 0))) :=
      h0.α
    rw [τ.cover.α_α] at h1
    rw [hp0]
    exact h1.cylReach (cylReach_of_sameSV (sameSV_of_cut_vert rfl
      ((VFCurve.cut_vert_eq_outC_iff E.hS (sIdx E.n 0) o₀).2 ho₀s).symm))
  have hD : ∀ k ≤ K, τ.InStripD E.S (p k) := by
    intro k
    induction k with
    | zero => intro _; exact hD0
    | succ k ih =>
      intro hk
      exact (ih (by omega)).α.cylReach (cylReach_of_sameSV (hstep k (by omega)))
  have hPK := C.avail_stop (hD K le_rfl) (hpQ K) hiK
  obtain ⟨k0, hk0, hk0min⟩ : ∃ k0, τ.gR E.S E.a (τ.sface E.S (τ.cover.α (p k0))) =
      τ.hR E.S E.a (τ.sface E.S (τ.cover.α (p k0))) ∧ ∀ j < k0,
      τ.gR E.S E.a (τ.sface E.S (τ.cover.α (p j))) ≠
        τ.hR E.S E.a (τ.sface E.S (τ.cover.α (p j))) := by
    classical
    have hex' : ∃ k, τ.gR E.S E.a (τ.sface E.S (τ.cover.α (p k))) =
        τ.hR E.S E.a (τ.sface E.S (τ.cover.α (p k))) := ⟨K, hPK⟩
    exact ⟨Nat.find hex', Nat.find_spec hex', fun j hj => Nat.find_min hex' hj⟩
  have hk0K : k0 ≤ K := by
    by_contra h
    exact hk0min K (by omega) hPK
  rcases Nat.eq_zero_or_pos k0 with h0 | hpos
  · subst h0
    have h0D := hD0
    rw [hp0] at h0D hk0
    exact C.avail_start h0D ho₀s ho₀Q hk0
  · obtain ⟨j, rfl⟩ : ∃ j, k0 = j + 1 := ⟨k0 - 1, by omega⟩
    exact C.avail_step (hD j (by omega)) (hpQ j) (hD (j + 1) hk0K) (hpQ (j + 1))
      (hstep j (by omega)) (hk0min j (by omega)) hk0
end ArcCtx
end SixData
end GNW.CMap.TorusCoords
end

-- === MOD 279: GNW.TorusSixArcArms ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords} {n : ℕ}
  {S : M.VFCurve n}
variable (τ S) in
public structure Arm (φ : τ.SFace S → ℤ) (G : τ.SFace S → Prop) (F : τ.SFace S) where
  len : ℕ
  P : ℕ → τ.SFace S
  v : ℕ → D × ℤ × ℤ
  P0 : P 0 = F
  atL : ∀ i < len, τ.AtV S (P i) (v i)
  atR : ∀ i < len, τ.AtV S (P (i + 1)) (v i)
  val : ∀ i ≤ len, φ (P i) = φ F - i
  last : G (P len)
namespace Arm
variable {φ : τ.SFace S → ℤ} {G : τ.SFace S → Prop} {F : τ.SFace S}
lemma inStrip (A : τ.Arm S φ G F) (hF : τ.InStrip S F) : ∀ i ≤ A.len, τ.InStrip S (A.P i) := by
  intro i hi
  induction i with
  | zero => rw [A.P0]; exact hF
  | succ i ih =>
    have h := ih (by omega)
    by_cases he : A.P i = A.P (i + 1)
    · rw [← he]; exact h
    · exact InStrip.of_adj h ((A.atL i (by omega)).adj (A.atR i (by omega)) he)
lemma bound (A : τ.Arm S φ G F) (hF : τ.InStrip S F) {ψ : τ.SFace S → ℤ}
    (hψ : ∀ X Y u, τ.InStrip S X → τ.AtV S X u → τ.AtV S Y u → |ψ X - ψ Y| ≤ 1) :
    ∀ i ≤ A.len, |ψ (A.P i) - ψ F| ≤ i := by
  intro i hi
  induction i with
  | zero => simp [A.P0]
  | succ i ih =>
    have h1 := ih (by omega)
    have h2 := hψ _ _ _ (A.inStrip hF i (by omega)) (A.atL i (by omega)) (A.atR i (by omega))
    rw [abs_sub_comm] at h2
    have h3 := abs_sub_le (ψ (A.P (i + 1))) (ψ (A.P i)) (ψ F)
    push_cast
    linarith
lemma trunc (A : τ.Arm S φ G F) {i : ℕ} (hi : i ≤ A.len) (hG : G (A.P i)) :
    ∃ A' : τ.Arm S φ G F, A'.len = i ∧ (∀ k ≤ i, A'.P k = A.P k) ∧ ∀ k < i, A'.v k = A.v k :=
  ⟨⟨i, A.P, A.v, A.P0, fun k hk => A.atL k (by omega), fun k hk => A.atR k (by omega),
    fun k hk => A.val k (by omega), hG⟩, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
lemma replace (A : τ.Arm S φ G F) {i : ℕ} (hi : i < A.len) {Z : τ.SFace S}
    (hZ : τ.AtV S Z (A.v i)) (hZv : φ Z = φ F - (i + 1)) (hZG : G Z) :
    ∃ A' : τ.Arm S φ G F, A'.len = i + 1 ∧ (∀ k ≤ i, A'.P k = A.P k) ∧
      ∀ k ≤ i, A'.v k = A.v k := by
  refine ⟨⟨i + 1, fun k => if k ≤ i then A.P k else Z, A.v, ?_, ?_, ?_, ?_, ?_⟩, rfl, ?_,
    fun _ _ => rfl⟩
  · show (if 0 ≤ i then A.P 0 else Z) = F
    rw [if_pos (Nat.zero_le _), A.P0]
  · intro k hk
    show τ.AtV S (if k ≤ i then A.P k else Z) (A.v k)
    rw [if_pos (by omega)]
    exact A.atL k (by omega)
  · intro k hk
    show τ.AtV S (if k + 1 ≤ i then A.P (k + 1) else Z) (A.v k)
    by_cases h : k + 1 ≤ i
    · rw [if_pos h]
      exact A.atR k (by omega)
    · rw [if_neg h]
      obtain rfl : k = i := by omega
      exact hZ
  · intro k hk
    show φ (if k ≤ i then A.P k else Z) = φ F - k
    by_cases h : k ≤ i
    · rw [if_pos h]
      exact A.val k (by omega)
    · rw [if_neg h, hZv]
      obtain rfl : k = i + 1 := by omega
      push_cast
      ring
  · show G (if i + 1 ≤ i then A.P (i + 1) else Z)
    rw [if_neg (by omega)]
    exact hZG
  · intro k hk
    show (if k ≤ i then A.P k else Z) = A.P k
    rw [if_pos hk]
lemma nil (hG : G F) : Nonempty (τ.Arm S φ G F) := by
  obtain ⟨p, -⟩ := τ.cover.face_surjective F.1
  refine ⟨⟨0, fun _ => F, fun _ => p, rfl, fun k hk => absurd hk (Nat.not_lt_zero k),
    fun k hk => absurd hk (Nat.not_lt_zero k), ?_, hG⟩⟩
  intro k hk
  obtain rfl : k = 0 := by omega
  simp
section Shift
variable (hS : S.IsSimple) (hF : τ.InStrip S F)
  (hsh : ∀ (X : τ.SFace S) (t : ℤ), τ.InStrip S X →
    φ (τ.sshift S (t • τ.curveCls S) X) = φ X + t * (n + 1))
  (hGsh : ∀ (X : τ.SFace S) (t : ℤ), G X → G (τ.sshift S (t • τ.curveCls S) X))
include hS hF hsh hGsh
lemma cut_face (A : τ.Arm S φ G F) {i j : ℕ} (hij : i < j) (hj : j ≤ A.len) {t : ℤ}
    (h : A.P j = τ.sshift S (t • τ.curveCls S) (A.P i)) :
    ∃ A' : τ.Arm S φ G F, A'.len + (j - i) = A.len ∧ (∀ k ≤ i, A'.P k = A.P k) ∧
      ∀ k < i, A'.v k = A.v k := by
  have hPi := A.inStrip hF i (by omega)
  have hback : τ.sshift S ((-t) • τ.curveCls S) (A.P j) = A.P i := by
    rw [h, sshift_add, ← add_smul, add_neg_cancel, zero_smul, sshift_zero]
  have ht : t * ((n : ℤ) + 1) = (i : ℤ) - j := by
    have e1 := A.val j hj
    have e2 := A.val i (by omega)
    have e3 := hsh (A.P i) t hPi
    rw [← h] at e3
    linarith
  refine ⟨⟨A.len - (j - i),
    fun k => if k < i then A.P k else τ.sshift S ((-t) • τ.curveCls S) (A.P (k + (j - i))),
    fun k => if k < i then A.v k else
      ((A.v (k + (j - i))).1, (A.v (k + (j - i))).2 + (-t) • τ.curveCls S),
    ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · show (if 0 < i then A.P 0 else τ.sshift S ((-t) • τ.curveCls S) (A.P (0 + (j - i)))) = F
    by_cases h0 : 0 < i
    · rw [if_pos h0, A.P0]
    · rw [if_neg h0]
      obtain rfl : i = 0 := by omega
      rw [show 0 + (j - 0) = j by omega, hback, A.P0]
  · intro k hk
    show τ.AtV S (if k < i then A.P k else τ.sshift S ((-t) • τ.curveCls S) (A.P (k + (j - i))))
      (if k < i then A.v k else
        ((A.v (k + (j - i))).1, (A.v (k + (j - i))).2 + (-t) • τ.curveCls S))
    by_cases hk' : k < i
    · rw [if_pos hk', if_pos hk']
      exact A.atL k (by omega)
    · rw [if_neg hk', if_neg hk']
      exact (A.atL (k + (j - i)) (by omega)).translate _
  · intro k hk
    show τ.AtV S (if k + 1 < i then A.P (k + 1) else
        τ.sshift S ((-t) • τ.curveCls S) (A.P (k + 1 + (j - i))))
      (if k < i then A.v k else
        ((A.v (k + (j - i))).1, (A.v (k + (j - i))).2 + (-t) • τ.curveCls S))
    by_cases h1 : k + 1 < i
    · rw [if_pos h1, if_pos (by omega)]
      exact A.atR k (by omega)
    by_cases h2 : k < i
    · rw [if_neg h1, if_pos h2, show k + 1 + (j - i) = j by omega, hback]
      obtain rfl : i = k + 1 := by omega
      exact A.atR k (by omega)
    · rw [if_neg h1, if_neg h2]
      have := (A.atR (k + (j - i)) (by omega)).translate ((-t) • τ.curveCls S)
      rwa [show k + (j - i) + 1 = k + 1 + (j - i) by omega] at this
  · intro k hk
    show φ (if k < i then A.P k else τ.sshift S ((-t) • τ.curveCls S) (A.P (k + (j - i)))) =
      φ F - k
    by_cases hk' : k < i
    · rw [if_pos hk']
      exact A.val k (by omega)
    · rw [if_neg hk', hsh _ _ (A.inStrip hF _ (by omega)), A.val _ (by omega)]
      have e : ((k + (j - i) : ℕ) : ℤ) = k + j - i := by omega
      rw [e]
      linear_combination -ht
  · show G (if A.len - (j - i) < i then A.P (A.len - (j - i)) else
      τ.sshift S ((-t) • τ.curveCls S) (A.P (A.len - (j - i) + (j - i))))
    rw [if_neg (by omega), show A.len - (j - i) + (j - i) = A.len by omega]
    exact hGsh _ _ A.last
  · show A.len - (j - i) + (j - i) = A.len
    omega
  · intro k hk
    show (if k < i then A.P k else
      τ.sshift S ((-t) • τ.curveCls S) (A.P (k + (j - i)))) = A.P k
    by_cases hk' : k < i
    · rw [if_pos hk']
    · rw [if_neg hk']
      obtain rfl : k = i := by omega
      rw [show k + (j - k) = j by omega, hback]
  · intro k hk
    show (if k < i then A.v k else _) = A.v k
    rw [if_pos hk]
lemma cut_vert (A : τ.Arm S φ G F)
    (hlip : ∀ X Y u, τ.InStrip S X → τ.AtV S X u → τ.AtV S Y u → |φ X - φ Y| ≤ 1)
    {i j : ℕ} (hij : i < j) (hj : j < A.len) {t : ℤ}
    (h : SameSV S ((A.v i).1, (A.v i).2 + t • τ.curveCls S) (A.v j)) :
    ∃ A' : τ.Arm S φ G F, A'.len + (j - i) = A.len ∧ (∀ k ≤ i, A'.P k = A.P k) ∧
      ∀ k ≤ i, A'.v k = A.v k := by
  have hs : SameSV S ((A.v j).1, (A.v j).2 + (-t) • τ.curveCls S) (A.v i) := by
    have h1 : (A.v i).2 + t • τ.curveCls S = (A.v j).2 := h.1
    refine ⟨?_, h.2.symm⟩
    show (A.v j).2 + (-t) • τ.curveCls S = (A.v i).2
    rw [← h1, neg_smul, add_neg_cancel_right]
  have hYj : τ.AtV S (τ.sshift S ((-t) • τ.curveCls S) (A.P j)) (A.v i) :=
    AtV.congr hs ((A.atL j hj).translate _)
  have hYj1 : τ.AtV S (τ.sshift S ((-t) • τ.curveCls S) (A.P (j + 1))) (A.v i) :=
    AtV.congr hs ((A.atR j hj).translate _)
  have ht : t * ((n : ℤ) + 1) = (i : ℤ) - j := by
    have e1 := hlip _ _ _ (A.inStrip hF i (by omega)) (A.atL i (by omega)) hYj1
    have e2 := hlip _ _ _ (A.inStrip hF (i + 1) (by omega)) (A.atR i (by omega)) hYj
    rw [hsh _ _ (A.inStrip hF (j + 1) (by omega)), A.val (j + 1) (by omega),
      A.val i (by omega)] at e1
    rw [hsh _ _ (A.inStrip hF j (by omega)), A.val j (by omega), A.val (i + 1) (by omega)] at e2
    rw [abs_le] at e1 e2
    push_cast at e1 e2
    obtain ⟨e1a, e1b⟩ := e1
    obtain ⟨e2a, e2b⟩ := e2
    linarith
  refine ⟨⟨A.len - (j - i),
    fun k => if k ≤ i then A.P k else τ.sshift S ((-t) • τ.curveCls S) (A.P (k + (j - i))),
    fun k => if k ≤ i then A.v k else
      ((A.v (k + (j - i))).1, (A.v (k + (j - i))).2 + (-t) • τ.curveCls S),
    ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · show (if 0 ≤ i then A.P 0 else τ.sshift S ((-t) • τ.curveCls S) (A.P (0 + (j - i)))) = F
    rw [if_pos (Nat.zero_le _), A.P0]
  · intro k hk
    show τ.AtV S (if k ≤ i then A.P k else τ.sshift S ((-t) • τ.curveCls S) (A.P (k + (j - i))))
      (if k ≤ i then A.v k else
        ((A.v (k + (j - i))).1, (A.v (k + (j - i))).2 + (-t) • τ.curveCls S))
    by_cases hk' : k ≤ i
    · rw [if_pos hk', if_pos hk']
      exact A.atL k (by omega)
    · rw [if_neg hk', if_neg hk']
      exact (A.atL (k + (j - i)) (by omega)).translate _
  · intro k hk
    show τ.AtV S (if k + 1 ≤ i then A.P (k + 1) else
        τ.sshift S ((-t) • τ.curveCls S) (A.P (k + 1 + (j - i))))
      (if k ≤ i then A.v k else
        ((A.v (k + (j - i))).1, (A.v (k + (j - i))).2 + (-t) • τ.curveCls S))
    by_cases h1 : k + 1 ≤ i
    · rw [if_pos h1, if_pos (by omega)]
      exact A.atR k (by omega)
    by_cases h2 : k ≤ i
    · rw [if_neg h1, if_pos h2]
      obtain rfl : k = i := by omega
      rw [show k + 1 + (j - k) = j + 1 by omega]
      exact hYj1
    · rw [if_neg h1, if_neg h2]
      have := (A.atR (k + (j - i)) (by omega)).translate ((-t) • τ.curveCls S)
      rwa [show k + (j - i) + 1 = k + 1 + (j - i) by omega] at this
  · intro k hk
    show φ (if k ≤ i then A.P k else τ.sshift S ((-t) • τ.curveCls S) (A.P (k + (j - i)))) =
      φ F - k
    by_cases hk' : k ≤ i
    · rw [if_pos hk']
      exact A.val k (by omega)
    · rw [if_neg hk', hsh _ _ (A.inStrip hF _ (by omega)), A.val _ (by omega)]
      have e : ((k + (j - i) : ℕ) : ℤ) = k + j - i := by omega
      rw [e]
      linear_combination -ht
  · show G (if A.len - (j - i) ≤ i then A.P (A.len - (j - i)) else
      τ.sshift S ((-t) • τ.curveCls S) (A.P (A.len - (j - i) + (j - i))))
    rw [if_neg (by omega), show A.len - (j - i) + (j - i) = A.len by omega]
    exact hGsh _ _ A.last
  · show A.len - (j - i) + (j - i) = A.len
    omega
  · intro k hk
    show (if k ≤ i then A.P k else _) = A.P k
    rw [if_pos hk]
  · intro k hk
    show (if k ≤ i then A.v k else _) = A.v k
    rw [if_pos hk]
end Shift
lemma cons {X₁ : τ.SFace S} (A : τ.Arm S φ G X₁) {u : D × ℤ × ℤ} (hFu : τ.AtV S F u)
    (hXu : τ.AtV S X₁ u) (hv : φ X₁ = φ F - 1) :
    ∃ A' : τ.Arm S φ G F, A'.len = A.len + 1 ∧ A'.v 0 = u ∧ A'.P 1 = X₁ := by
  refine ⟨⟨A.len + 1, fun k => if k = 0 then F else A.P (k - 1),
    fun k => if k = 0 then u else A.v (k - 1), if_pos rfl, ?_, ?_, ?_, ?_⟩, rfl, ?_, ?_⟩
  · intro k hk
    show τ.AtV S (if k = 0 then F else A.P (k - 1)) (if k = 0 then u else A.v (k - 1))
    rcases k with _ | k
    · simpa using hFu
    · simpa using A.atL k (by omega)
  · intro k hk
    show τ.AtV S (if k + 1 = 0 then F else A.P (k + 1 - 1)) (if k = 0 then u else A.v (k - 1))
    rcases k with _ | k
    · simpa [A.P0] using hXu
    · simpa using A.atR k (by omega)
  · intro k hk
    show φ (if k = 0 then F else A.P (k - 1)) = φ F - k
    rcases k with _ | k
    · simp
    · have e : (if k + 1 = 0 then F else A.P (k + 1 - 1)) = A.P k := by simp
      rw [e, A.val k (by omega), hv]
      push_cast
      ring
  · show G (if A.len + 1 = 0 then F else A.P (A.len + 1 - 1))
    simpa using A.last
  · show (if 0 = 0 then u else A.v (0 - 1)) = u
    exact if_pos rfl
  · show (if 1 = 0 then F else A.P (1 - 1)) = X₁
    simp [A.P0]
end Arm
section MArm
variable {a : ℤ → ℤ} {G : ℤ → τ.SFace S} (hG : ∀ k, τ.InStrip S (G k)) {χ : τ.cover.Face → ℤ}
  (hχ : τ.SLip S χ) (hχG : ∀ k, χ (G k).1 = a k)
include hG hχ hχG
lemma exists_mdistArm_aux (d : ℕ) : ∀ (X : τ.SFace S) (k : ℤ), τ.InStrip S X →
    τ.mdist S a G X = a k + τ.sdist S (G k) X → τ.sdist S (G k) X = d →
    Nonempty (τ.Arm S (τ.mdist S a G) (fun Z => ∃ k, Z = G k) X) := by
  induction d with
  | zero =>
    intro X k hX _ hd
    have e : G k = X := ((hG k).symm.trans hX).dist_eq_zero_iff.1 hd
    exact Arm.nil ⟨k, e.symm⟩
  | succ d ih =>
    intro X k hX hk hd
    have hne : X ≠ G k := by
      rintro rfl
      simp [sdist] at hd
    obtain ⟨p, hp⟩ := (hX.symm.trans (hG k)).exists_walk_length_eq_dist
    obtain ⟨Y, hXY, p', rfl⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hne p
    have hY := InStrip.of_adj hX hXY
    have h1 := (mdist_spec hG hχ hχG hY).2 k
    have h2 : τ.sdist S (G k) Y ≤ p'.length := by
      unfold sdist
      rw [SimpleGraph.dist_comm]
      exact SimpleGraph.dist_le p'
    rw [SimpleGraph.Walk.length_cons] at hp
    have h3 : τ.sdist S (G k) X = p'.length + 1 := by
      unfold sdist
      rw [SimpleGraph.dist_comm, ← hp]
    have hl := (abs_le.1 (mdist_lip hG hχ hχG hX hXY)).2
    rw [hk, hd] at hl
    push_cast at hl
    have hdY : τ.sdist S (G k) Y = d := by
      have e1 : p'.length = d := by omega
      have e2 : (d : ℤ) ≤ τ.sdist S (G k) Y := by linarith
      omega
    have hkY : τ.mdist S a G Y = a k + τ.sdist S (G k) Y := by
      rw [hdY] at h1 ⊢
      linarith
    obtain ⟨A⟩ := ih Y k hY hkY hdY
    obtain ⟨u, hXu, hYu⟩ := exists_atV_of_adj hXY
    have hv : τ.mdist S a G Y = τ.mdist S a G X - 1 := by
      rw [hkY, hk, hdY, hd]
      push_cast
      ring
    obtain ⟨A', -⟩ := A.cons hXu hYu hv
    exact ⟨A'⟩
theorem exists_mdistArm {X : τ.SFace S} (hX : τ.InStrip S X) :
    Nonempty (τ.Arm S (τ.mdist S a G) (fun Z => ∃ k, Z = G k) X) := by
  obtain ⟨⟨k, hk⟩, -⟩ := mdist_spec hG hχ hχG hX
  exact exists_mdistArm_aux hG hχ hχG _ X k hX hk rfl
end MArm
namespace SixData
variable {E : SixData τ}
namespace ArcCtx
variable (C : E.ArcCtx)
include C
theorem exists_fArm {X : τ.SFace E.S} (hX : τ.InStrip E.S X) :
    Nonempty (τ.Arm E.S (τ.fL E.S) (fun Z => ∃ k, Z = τ.lGap E.S k) X) :=
  exists_mdistArm (a := fun k => k) (inStrip_lGap E.hS) C.q_lip C.hQL hX
theorem exists_gArm {X : τ.SFace E.S} (hX : τ.InStrip E.S X) :
    Nonempty (τ.Arm E.S (τ.gR E.S E.a) (fun Z => ∃ k, Z = τ.rGap E.S E.a k) X) :=
  exists_mdistArm (a := fun k => k + 1) C.hR0 (strip_sLip_add_one E.hS C.hR0 C.φ_lip C.φR)
    (strip_rGap_add_one E.hS C.hR0 C.φ_lip C.φR) hX
end ArcCtx
end SixData
end GNW.CMap.TorusCoords
end

-- === MOD 280: GNW.TorusSixArcStripCfg ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
namespace SixData
variable {E : SixData τ}
namespace ArcCtx
public structure Cfg (C : E.ArcCtx) where
  F : τ.SFace E.S
  hF : τ.InStrip E.S F
  hFg : τ.gR E.S E.a F = τ.fL E.S F
  hFq : C.hQ F.1 = τ.fL E.S F
  L : τ.Arm E.S (τ.fL E.S) (fun Z => ∃ k, Z = τ.lGap E.S k) F
  R : τ.Arm E.S (τ.gR E.S E.a) (fun Z => ∃ k, Z = τ.rGap E.S E.a k) F
  hL : 1 ≤ L.len
  free : ∀ Z, τ.AtV E.S Z (L.v 0) → τ.fL E.S F ≤ τ.gR E.S E.a Z
namespace Cfg
variable {C : E.ArcCtx} (X : C.Cfg)
public def IsMin : Prop := ∀ Y : C.Cfg, X.L.len + X.R.len ≤ Y.L.len + Y.R.len
public def withL (L' : τ.Arm E.S (τ.fL E.S) (fun Z => ∃ k, Z = τ.lGap E.S k) X.F) (hL' : 1 ≤ L'.len)
    (hv : L'.v 0 = X.L.v 0) : C.Cfg where
  F := X.F
  hF := X.hF
  hFg := X.hFg
  hFq := X.hFq
  L := L'
  R := X.R
  hL := hL'
  free := by rw [hv]; exact X.free
public def withR (R' : τ.Arm E.S (τ.gR E.S E.a) (fun Z => ∃ k, Z = τ.rGap E.S E.a k) X.F) : C.Cfg where
  F := X.F
  hF := X.hF
  hFg := X.hFg
  hFq := X.hFq
  L := X.L
  R := R'
  hL := X.hL
  free := X.free
variable {X}
lemma IsMin.L_le (hX : X.IsMin)
    (L' : τ.Arm E.S (τ.fL E.S) (fun Z => ∃ k, Z = τ.lGap E.S k) X.F) (hL' : 1 ≤ L'.len)
    (hv : L'.v 0 = X.L.v 0) : X.L.len ≤ L'.len := by
  have := hX (X.withL L' hL' hv)
  simp only [withL] at this
  omega
lemma IsMin.R_le (hX : X.IsMin)
    (R' : τ.Arm E.S (τ.gR E.S E.a) (fun Z => ∃ k, Z = τ.rGap E.S E.a k) X.F) :
    X.R.len ≤ R'.len := by
  have := hX (X.withR R')
  simp only [withR] at this
  omega
variable (X)
lemma L_inStrip {i : ℕ} (hi : i ≤ X.L.len) : τ.InStrip E.S (X.L.P i) := X.L.inStrip X.hF i hi
lemma R_inStrip {j : ℕ} (hj : j ≤ X.R.len) : τ.InStrip E.S (X.R.P j) := X.R.inStrip X.hF j hj
lemma L_f {i : ℕ} (hi : i ≤ X.L.len) : τ.fL E.S (X.L.P i) = τ.fL E.S X.F - i := X.L.val i hi
lemma R_g {j : ℕ} (hj : j ≤ X.R.len) : τ.gR E.S E.a (X.R.P j) = τ.fL E.S X.F - j := by
  rw [X.R.val j hj, X.hFg]
lemma L_g {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ X.L.len) :
    τ.fL E.S X.F - i + 1 ≤ τ.gR E.S E.a (X.L.P i) := by
  induction i with
  | zero => omega
  | succ i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · have := X.free _ (X.L.atR 0 X.hL)
      push_cast
      linarith
    · have ih' := ih hpos (by omega)
      have hs := C.g_atV (X.L_inStrip (i := i) (by omega)) (X.L.atL i (by omega))
        (X.L.atR i (by omega))
      rw [abs_le] at hs
      push_cast
      linarith [hs.1, hs.2]
lemma R_f {j : ℕ} (hj : j ≤ X.R.len) : τ.fL E.S X.F - j ≤ τ.fL E.S (X.R.P j) := by
  have := X.R.bound X.hF (ψ := τ.fL E.S) (fun _ _ _ hX hXu hYu => C.f_atV hX hXu hYu) j hj
  rw [abs_le] at this
  linarith [this.1]
lemma L_q {i : ℕ} (hi : i ≤ X.L.len) : C.hQ (X.L.P i).1 = τ.fL E.S X.F - i := by
  have h1 := X.L.bound X.hF (ψ := fun Z => C.hQ Z.1) (fun _ _ _ _ hXu hYu => C.q_atV hXu hYu) i hi
  have h2 := C.q_le_h (X.L_inStrip hi)
  have h3 : τ.hR E.S E.a (X.L.P i) ≤ τ.fL E.S (X.L.P i) := min_le_left _ _
  rw [X.L_f hi] at h3
  rw [abs_le] at h1
  rw [X.hFq] at h1
  linarith [h1.1]
lemma R_q {j : ℕ} (hj : j ≤ X.R.len) : C.hQ (X.R.P j).1 = τ.fL E.S X.F - j := by
  have h1 := X.R.bound X.hF (ψ := fun Z => C.hQ Z.1) (fun _ _ _ _ hXu hYu => C.q_atV hXu hYu) j hj
  have h2 := C.q_le_h (X.R_inStrip hj)
  have h3 : τ.hR E.S E.a (X.R.P j) ≤ τ.gR E.S E.a (X.R.P j) := min_le_right _ _
  rw [X.R_g hj] at h3
  rw [abs_le] at h1
  rw [X.hFq] at h1
  linarith [h1.1]
lemma L_h {i : ℕ} (hi : i ≤ X.L.len) : τ.hR E.S E.a (X.L.P i) = τ.fL E.S X.F - i := by
  have h2 := C.q_le_h (X.L_inStrip hi)
  have h3 : τ.hR E.S E.a (X.L.P i) ≤ τ.fL E.S (X.L.P i) := min_le_left _ _
  rw [X.L_f hi] at h3
  rw [X.L_q hi] at h2
  linarith
lemma R_h {j : ℕ} (hj : j ≤ X.R.len) : τ.hR E.S E.a (X.R.P j) = τ.fL E.S X.F - j := by
  have h2 := C.q_le_h (X.R_inStrip hj)
  have h3 : τ.hR E.S E.a (X.R.P j) ≤ τ.gR E.S E.a (X.R.P j) := min_le_right _ _
  rw [X.R_g hj] at h3
  rw [X.R_q hj] at h2
  linarith
lemma F_ne_lGap (k : ℤ) : X.F ≠ τ.lGap E.S k := by
  intro h
  have h1 := C.g_lGap k
  have h2 := X.hFg
  rw [h, C.f_lGap] at h2
  linarith
lemma F_ne_rGap (k : ℤ) : X.F ≠ τ.rGap E.S E.a k := by
  intro h
  have h1 := C.f_rGap k
  have h2 := X.hFg
  rw [h, C.g_rGap] at h2
  linarith
lemma R_len_pos : 1 ≤ X.R.len := by
  by_contra h0
  have h0 : X.R.len = 0 := by omega
  obtain ⟨k, hk⟩ := X.R.last
  rw [h0, X.R.P0] at hk
  exact X.F_ne_rGap k hk
end Cfg
end ArcCtx
end SixData
end GNW.CMap.TorusCoords
end

-- === MOD 281: GNW.TorusSixArcStripFace ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
namespace SixData
variable {E : SixData τ}
namespace ArcCtx
namespace Cfg
variable {C : E.ArcCtx} {X : C.Cfg}
lemma IsMin.L_hole (hX : X.IsMin) {i : ℕ} (hi : i < X.L.len) :
    (X.L.P i).2 ≠ E.S.hOut ∧ (X.L.P i).2 ≠ E.S.hIn := by
  have hsi := X.L_inStrip hi.le
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨k, hk⟩ := C.lGap_of_hOut hsi h
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [X.L.P0] at hk
      exact X.F_ne_lGap k hk
    · obtain ⟨A', hlen, -, hv⟩ := X.L.trunc hi.le ⟨k, hk⟩
      have := hX.L_le A' (by omega) (hv 0 hpos)
      omega
  · obtain ⟨k, hk⟩ := C.rGap_of_hIn hsi h
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [X.L.P0] at hk
      exact X.F_ne_rGap k hk
    · have h1 := X.L_g (i := i) (by omega) hi.le
      have h2 := X.L_f hi.le
      rw [hk] at h1 h2
      have h3 := C.g_rGap k
      have h4 := C.f_rGap k
      linarith
lemma IsMin.R_hole (hX : X.IsMin) {j : ℕ} (hj : j < X.R.len) :
    (X.R.P j).2 ≠ E.S.hOut ∧ (X.R.P j).2 ≠ E.S.hIn := by
  have hsj := X.R_inStrip hj.le
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨k, hk⟩ := C.lGap_of_hOut hsj h
    have h1 := X.R_g hj.le
    have h2 := X.R_f hj.le
    rw [hk] at h1 h2
    have h3 := C.f_lGap k
    have h4 := C.g_lGap k
    linarith
  · obtain ⟨k, hk⟩ := C.rGap_of_hIn hsj h
    obtain ⟨A', hlen, -, -⟩ := X.R.trunc hj.le ⟨k, hk⟩
    have := hX.R_le A'
    omega
lemma IsMin.L_face_lt (hX : X.IsMin) {i i' : ℕ} (hii : i < i') (hi' : i' < X.L.len)
    (h : (X.L.P i).2 = (X.L.P i').2) : False := by
  have hi : i < X.L.len := hii.trans hi'
  obtain ⟨hout, hin⟩ := hX.L_hole hi
  obtain ⟨t, ht⟩ := C.sface_eq_shift (X.L_inStrip hi.le) (X.L_inStrip hi'.le) h hin hout
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · rw [X.L.P0] at ht
    have h1 := C.f_shift X.hF t
    have h2 := C.g_shift X.hF t
    rw [← ht] at h1 h2
    have h3 := X.L_f hi'.le
    have h4 := X.L_g (i := i') (by omega) hi'.le
    have h5 := X.hFg
    linarith
  · have hsh : ∀ (Z : τ.SFace E.S) (t : ℤ), τ.InStrip E.S Z →
        τ.fL E.S (τ.sshift E.S (t • τ.curveCls E.S) Z) = τ.fL E.S Z + t * (E.n + 1) :=
      fun Z t hZ => C.f_shift hZ t
    have hGsh : ∀ (Z : τ.SFace E.S) (t : ℤ), (∃ k, Z = τ.lGap E.S k) →
        ∃ k, τ.sshift E.S (t • τ.curveCls E.S) Z = τ.lGap E.S k := by
      rintro Z t ⟨k, rfl⟩
      exact ⟨k + t * (E.n + 1), (lGap_add_zsmul k t).symm⟩
    obtain ⟨A', hlen, -, hv⟩ := X.L.cut_face E.hS X.hF hsh hGsh hii hi'.le ht
    have := hX.L_le A' (by omega) (hv 0 hpos)
    omega
lemma IsMin.R_face_lt (hX : X.IsMin) {j j' : ℕ} (hjj : j < j') (hj' : j' < X.R.len)
    (h : (X.R.P j).2 = (X.R.P j').2) : False := by
  have hj : j < X.R.len := hjj.trans hj'
  obtain ⟨hout, hin⟩ := hX.R_hole hj
  obtain ⟨t, ht⟩ := C.sface_eq_shift (X.R_inStrip hj.le) (X.R_inStrip hj'.le) h hin hout
  have hsh : ∀ (Z : τ.SFace E.S) (t : ℤ), τ.InStrip E.S Z →
      τ.gR E.S E.a (τ.sshift E.S (t • τ.curveCls E.S) Z) = τ.gR E.S E.a Z + t * (E.n + 1) :=
    fun Z t hZ => C.g_shift hZ t
  have hGsh : ∀ (Z : τ.SFace E.S) (t : ℤ), (∃ k, Z = τ.rGap E.S E.a k) →
      ∃ k, τ.sshift E.S (t • τ.curveCls E.S) Z = τ.rGap E.S E.a k := by
    rintro Z t ⟨k, rfl⟩
    exact ⟨k + t * (E.n + 1), (rGap_add_zsmul E.a k t).symm⟩
  obtain ⟨A', hlen, -, -⟩ := X.R.cut_face E.hS X.hF hsh hGsh hjj hj'.le ht
  have := hX.R_le A'
  omega
lemma IsMin.L_face_inj (hX : X.IsMin) {i i' : ℕ} (hi : i < X.L.len) (hi' : i' < X.L.len)
    (h : (X.L.P i).2 = (X.L.P i').2) : i = i' := by
  rcases lt_trichotomy i i' with hlt | heq | hgt
  · exact (hX.L_face_lt hlt hi' h).elim
  · exact heq
  · exact (hX.L_face_lt hgt hi h.symm).elim
lemma IsMin.R_face_inj (hX : X.IsMin) {j j' : ℕ} (hj : j < X.R.len) (hj' : j' < X.R.len)
    (h : (X.R.P j).2 = (X.R.P j').2) : j = j' := by
  rcases lt_trichotomy j j' with hlt | heq | hgt
  · exact (hX.R_face_lt hlt hj' h).elim
  · exact heq
  · exact (hX.R_face_lt hgt hj h.symm).elim
lemma IsMin.LR_face (hX : X.IsMin) {i j : ℕ} (hi : i < X.L.len) (hj1 : 1 ≤ j) (hj : j < X.R.len) :
    (X.L.P i).2 ≠ (X.R.P j).2 := by
  intro h
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · have h' : (X.R.P 0).2 = (X.R.P j).2 := by rw [X.R.P0, ← h, X.L.P0]
    have := hX.R_face_inj (by omega) hj h'
    omega
  · obtain ⟨hout, hin⟩ := hX.L_hole hi
    obtain ⟨t, ht⟩ := C.sface_eq_shift (X.L_inStrip hi.le) (X.R_inStrip hj.le) h hin hout
    have h1 := C.f_shift (X.L_inStrip hi.le) t
    have h2 := C.g_shift (X.L_inStrip hi.le) t
    rw [← ht] at h1 h2
    have h3 := X.L_f hi.le
    have h4 := X.L_g (i := i) (by omega) hi.le
    have h5 := X.R_g hj.le
    have h6 := X.R_f hj.le
    linarith
end Cfg
end ArcCtx
end SixData
end GNW.CMap.TorusCoords
end

-- === MOD 282: GNW.TorusSixArcStripVert ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
namespace SixData
variable {E : SixData τ}
namespace ArcCtx
namespace Cfg
variable {C : E.ArcCtx} {X : C.Cfg}
lemma IsMin.L_vert_inj (hX : X.IsMin) {i i' : ℕ} (hi : i < X.L.len) (hi' : i' < X.L.len)
    (h : E.S.cut.vert (X.L.v i).1 = E.S.cut.vert (X.L.v i').1) : i = i' := by
  have key : ∀ {a b : ℕ}, a < b → b < X.L.len →
      E.S.cut.vert (X.L.v a).1 = E.S.cut.vert (X.L.v b).1 → False := by
    intro a b hab hb hv
    have ha : a < X.L.len := lt_trans hab hb
    have hua := (X.L.atL a ha).inStripD E.hS (X.L_inStrip ha.le)
    have hub := (X.L.atL b hb).inStripD E.hS (X.L_inStrip hb.le)
    obtain ⟨t, ht⟩ := C.vert_shift hua hub hv
    obtain ⟨L', hlen, -, hv'⟩ := X.L.cut_vert E.hS X.hF (fun Y t hY => C.f_shift hY t)
      (fun Y t hY => by
        obtain ⟨k, rfl⟩ := hY
        exact ⟨k + t * (E.n + 1), (lGap_add_zsmul k t).symm⟩)
      (fun _ _ _ hY hYu hZu => C.f_atV hY hYu hZu) hab hb ht
    have h1 : 1 ≤ L'.len := by omega
    have := hX.L_le L' h1 (hv' 0 (Nat.zero_le _))
    omega
  rcases lt_trichotomy i i' with hlt | heq | hgt
  · exact (key hlt hi' h).elim
  · exact heq
  · exact (key hgt hi h.symm).elim
lemma IsMin.R_vert_inj (hX : X.IsMin) {j j' : ℕ} (hj : j < X.R.len) (hj' : j' < X.R.len)
    (h : E.S.cut.vert (X.R.v j).1 = E.S.cut.vert (X.R.v j').1) : j = j' := by
  have key : ∀ {a b : ℕ}, a < b → b < X.R.len →
      E.S.cut.vert (X.R.v a).1 = E.S.cut.vert (X.R.v b).1 → False := by
    intro a b hab hb hv
    have ha : a < X.R.len := lt_trans hab hb
    have hua := (X.R.atL a ha).inStripD E.hS (X.R_inStrip ha.le)
    have hub := (X.R.atL b hb).inStripD E.hS (X.R_inStrip hb.le)
    obtain ⟨t, ht⟩ := C.vert_shift hua hub hv
    obtain ⟨R', hlen, -, -⟩ := X.R.cut_vert E.hS X.hF (fun Y t hY => C.g_shift hY t)
      (fun Y t hY => by
        obtain ⟨k, rfl⟩ := hY
        exact ⟨k + t * (E.n + 1), (rGap_add_zsmul E.a k t).symm⟩)
      (fun _ _ _ hY hYu hZu => C.g_atV hY hYu hZu) hab hb ht
    have := hX.R_le R'
    omega
  rcases lt_trichotomy j j' with hlt | heq | hgt
  · exact (key hlt hj' h).elim
  · exact heq
  · exact (key hgt hj h.symm).elim
variable (X)
lemma LR_vert {i j : ℕ} (hi : i < X.L.len) (hj : j < X.R.len) :
    E.S.cut.vert (X.L.v i).1 ≠ E.S.cut.vert (X.R.v j).1 := by
  intro hv
  have hLi := X.L_inStrip hi.le
  have hLi1 := X.L_inStrip (Nat.succ_le_of_lt hi)
  have hRj := X.R_inStrip hj.le
  have hRj1 := X.R_inStrip (Nat.succ_le_of_lt hj)
  have hu := (X.L.atL i hi).inStripD E.hS hLi
  have hw := (X.R.atL j hj).inStripD E.hS hRj
  obtain ⟨t, ht⟩ := C.vert_shift hw hu hv.symm
  set w := t • τ.curveCls E.S with hwdef
  have hA0 : τ.AtV E.S (τ.sshift E.S w (X.R.P j)) (X.L.v i) :=
    ((X.R.atL j hj).translate w).congr ht
  have hA1 : τ.AtV E.S (τ.sshift E.S w (X.R.P (j + 1))) (X.L.v i) :=
    ((X.R.atR j hj).translate w).congr ht
  have hS0 : τ.InStrip E.S (τ.sshift E.S w (X.R.P j)) := InStrip.sshift_zsmul E.hS hRj t
  have hS1 : τ.InStrip E.S (τ.sshift E.S w (X.R.P (j + 1))) := InStrip.sshift_zsmul E.hS hRj1 t
  have eh0 := C.h_shift hRj t
  have eh1 := C.h_shift hRj1 t
  have eg1 := C.g_shift hRj1 t
  rw [← hwdef] at eh0 eh1 eg1
  rw [X.R_h hj.le] at eh0
  rw [X.R_h (Nat.succ_le_of_lt hj)] at eh1
  rw [X.R_g (Nat.succ_le_of_lt hj)] at eg1
  have hLh0 := X.L_h hi.le
  have hLh1 := X.L_h (Nat.succ_le_of_lt hi)
  have d1 := C.h_atV hLi (X.L.atL i hi) hA1
  have d2 := C.h_atV hS0 hA0 (X.L.atR i hi)
  rw [hLh0, eh1] at d1
  rw [eh0, hLh1] at d2
  rw [abs_le] at d1 d2
  push_cast at d1 d2 eg1
  have hx : τ.fL E.S X.F - (i : ℤ) = τ.fL E.S X.F - (j : ℤ) + t * (E.n + 1) := by
    linarith [d1.1, d1.2, d2.1, d2.2]
  have hg : τ.gR E.S E.a (τ.sshift E.S w (X.R.P (j + 1))) = τ.fL E.S X.F - i - 1 := by
    rw [eg1]; linarith
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · have := X.free _ hA1
    rw [hg] at this
    push_cast at this
    linarith
  · have hLg := X.L_g hpos hi.le
    have d3 := C.g_atV hLi (X.L.atL i hi) hA1
    rw [hg, abs_le] at d3
    linarith [d3.1, d3.2]
end Cfg
end ArcCtx
end SixData
end GNW.CMap.TorusCoords
end

-- === MOD 283: GNW.TorusSixArcStripOnS ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
namespace SixData
variable {E : SixData τ}
namespace ArcCtx
namespace Cfg
variable {C : E.ArcCtx} (X : C.Cfg)
lemma L_sector {i : ℕ} (hi : i < X.L.len) {i₀ : Fin (E.n + 1)}
    (hv : M.vert (X.L.v i).1 = E.S.vertex i₀) : (X.L.v i).1 ∈ E.S.sector i₀ := by
  by_contra hns
  have hr : τ.InStripD E.S (X.L.v i) :=
    AtV.inStripD E.hS (X.L_inStrip (i := i) (by omega)) (X.L.atL i hi)
  obtain ⟨k, -, -, hk⟩ := C.rcopy_vals hr hv hns
  obtain ⟨-, -, hq0⟩ := hk _ (X.L.atL i hi)
  obtain ⟨-, hf1, hq1⟩ := hk _ (X.L.atR i hi)
  have e0 := X.L_q (i := i) (by omega)
  have e1 := X.L_q (i := i + 1) (by omega)
  have e2 := X.L_f (i := i + 1) (by omega)
  push_cast at e1 e2
  rcases hq0 with h0 | h0 <;> rcases hq1 with h1 | h1 <;> omega
lemma R_sector {j : ℕ} (hj : j < X.R.len) {i₀ : Fin (E.n + 1)}
    (hv : M.vert (X.R.v j).1 = E.S.vertex i₀) : (X.R.v j).1 ∉ E.S.sector i₀ := by
  have _ := hv
  intro hs
  have hr : τ.InStripD E.S (X.R.v j) :=
    AtV.inStripD E.hS (X.R_inStrip (j := j) (by omega)) (X.R.atL j hj)
  obtain ⟨k, -, -, hk⟩ := C.lcopy_vals hr hs
  obtain ⟨-, -, hq0⟩ := hk _ (X.R.atL j hj)
  obtain ⟨-, hg1, hq1⟩ := hk _ (X.R.atR j hj)
  have e0 := X.R_q (j := j) (by omega)
  have e1 := X.R_q (j := j + 1) (by omega)
  have e2 := X.R_g (j := j + 1) (by omega)
  push_cast at e1 e2
  rcases hq0 with h0 | h0 <;> rcases hq1 with h1 | h1 <;> omega
variable {X}
lemma IsMin.L_inner (hX : X.IsMin) {i : ℕ} (hi : i + 1 < X.L.len) (i₀ : Fin (E.n + 1)) :
    M.vert (X.L.v i).1 ≠ E.S.vertex i₀ := by
  intro hv
  have hi' : i < X.L.len := by omega
  have hs := X.L_sector hi' hv
  have hr : τ.InStripD E.S (X.L.v i) :=
    AtV.inStripD E.hS (X.L_inStrip (i := i) (by omega)) (X.L.atL i hi')
  obtain ⟨hsv, -⟩ := C.lcopy hr hs
  obtain ⟨k, hk1, -, hk⟩ := C.lcopy_vals hr hs
  obtain ⟨hf0, -, -⟩ := hk _ (X.L.atL i hi')
  obtain ⟨hf1, -, -⟩ := hk _ (X.L.atR i hi')
  have e0 := X.L_f (i := i) (by omega)
  have e1 := X.L_f (i := i + 1) (by omega)
  push_cast at e1
  have hkv : k = τ.fL E.S X.F - (i + 1) := by
    rcases hf0 with h0 | h0 <;> rcases hf1 with h1 | h1 <;> omega
  have hZ : τ.AtV E.S (τ.lGap E.S k) (X.L.v i) := by
    have h := atV_scf (τ := τ) (S := E.S) (E.S.outC i₀, (X.L.v i).2)
    rw [hk1] at h
    exact AtV.congr hsv.symm h
  obtain ⟨A', hlen, -, hv'⟩ := X.L.replace hi' hZ (by rw [C.f_lGap]; exact hkv) ⟨k, rfl⟩
  have := hX.L_le A' (by omega) (hv' 0 (Nat.zero_le _))
  omega
lemma IsMin.R_inner (hX : X.IsMin) {j : ℕ} (hj : j + 1 < X.R.len) (i₀ : Fin (E.n + 1)) :
    M.vert (X.R.v j).1 ≠ E.S.vertex i₀ := by
  intro hv
  have hj' : j < X.R.len := by omega
  have hns := X.R_sector hj' hv
  have hr : τ.InStripD E.S (X.R.v j) :=
    AtV.inStripD E.hS (X.R_inStrip (j := j) (by omega)) (X.R.atL j hj')
  obtain ⟨hsv, -⟩ := C.rcopy hr hv hns
  obtain ⟨k, -, hk1, hk⟩ := C.rcopy_vals hr hv hns
  obtain ⟨hg0, -, -⟩ := hk _ (X.R.atL j hj')
  obtain ⟨hg1, -, -⟩ := hk _ (X.R.atR j hj')
  have e0 := X.R_g (j := j) (by omega)
  have e1 := X.R_g (j := j + 1) (by omega)
  push_cast at e1
  have hkv : k + 1 = τ.gR E.S E.a X.F - (j + 1) := by
    rw [X.hFg]
    rcases hg0 with h0 | h0 <;> rcases hg1 with h1 | h1 <;> omega
  have hZ : τ.AtV E.S (τ.rGap E.S E.a k) (X.R.v j) := by
    have h := atV_ccf (τ := τ) (S := E.S) (E.S.inC i₀, (X.R.v j).2)
    rw [hk1] at h
    exact AtV.congr hsv.symm h
  obtain ⟨A', hlen, -, -⟩ := X.R.replace hj' hZ (by rw [C.g_rGap]; exact hkv) ⟨k, rfl⟩
  have := hX.R_le A'
  omega
end Cfg
end ArcCtx
end SixData
end GNW.CMap.TorusCoords
end

-- === MOD 284: GNW.TorusSixArcStrip ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
namespace SixData
variable {E : SixData τ}
namespace ArcCtx
namespace Cfg
variable {C : E.ArcCtx} (X : C.Cfg)
public def zF (k : ℕ) : τ.SFace E.S := if k ≤ X.L.len then X.L.P (X.L.len - k) else X.R.P (k - X.L.len)
public def zV (k : ℕ) : D × ℤ × ℤ := if k < X.L.len then X.L.v (X.L.len - 1 - k) else X.R.v (k - X.L.len)
lemma zF_le {k : ℕ} (hk : k ≤ X.L.len) : X.zF k = X.L.P (X.L.len - k) := by
  simp [zF, hk]
lemma zF_ge {k : ℕ} (hk : X.L.len ≤ k) : X.zF k = X.R.P (k - X.L.len) := by
  unfold zF
  split_ifs with h
  · have e : k = X.L.len := le_antisymm h hk
    rw [e, Nat.sub_self, X.L.P0, X.R.P0]
  · rfl
lemma zV_lt {k : ℕ} (hk : k < X.L.len) : X.zV k = X.L.v (X.L.len - 1 - k) := by
  simp [zV, hk]
lemma zV_ge {k : ℕ} (hk : X.L.len ≤ k) : X.zV k = X.R.v (k - X.L.len) := by
  simp [zV, show ¬ k < X.L.len by omega]
variable {X}
public def toStripArc (hX : X.IsMin) : E.StripArc C where
  m := X.L.len + X.R.len - 1
  p := X.L.len - 1
  hp := by have := X.hL; have := X.R_len_pos; omega
  Z := X.zF
  V := X.zV
  inStrip := by
    intro k hk
    have := X.R_len_pos
    by_cases h : k ≤ X.L.len
    · rw [X.zF_le h]; exact X.L_inStrip (by omega)
    · rw [X.zF_ge (by omega)]; exact X.R_inStrip (by omega)
  atL := by
    intro k hk
    have := X.R_len_pos
    by_cases h : k < X.L.len
    · rw [X.zF_le h.le, X.zV_lt h]
      have h' := X.L.atR (X.L.len - 1 - k) (by omega)
      rwa [show X.L.len - 1 - k + 1 = X.L.len - k by omega] at h'
    · rw [X.zF_ge (by omega), X.zV_ge (by omega)]
      exact X.R.atL _ (by omega)
  atR := by
    intro k hk
    have := X.R_len_pos
    by_cases h : k < X.L.len
    · rw [X.zF_le (by omega), X.zV_lt h]
      rw [show X.L.len - (k + 1) = X.L.len - 1 - k by omega]
      exact X.L.atL _ (by omega)
    · rw [X.zF_ge (by omega), X.zV_ge (by omega)]
      have h' := X.R.atR (k - X.L.len) (by omega)
      rwa [show k - X.L.len + 1 = k + 1 - X.L.len by omega] at h'
  up := by
    intro k hk
    have := X.hL
    rw [X.zF_le (by omega), X.zF_le (by omega), X.L_q (by omega), X.L_q (by omega)]
    omega
  down := by
    intro k hk1 hk2
    have := X.hL
    rw [X.zF_ge (by omega), X.zF_ge (by omega), X.R_q (by omega), X.R_q (by omega)]
    omega
  start := by
    rw [X.zF_le (Nat.zero_le _), Nat.sub_zero]
    exact X.L.last
  stop := by
    have := X.R_len_pos
    have := X.hL
    rw [X.zF_ge (by omega), show X.L.len + X.R.len - 1 + 1 - X.L.len = X.R.len by omega]
    exact X.R.last
  hole := by
    intro k hk1 hk2
    by_cases h : k ≤ X.L.len
    · rw [X.zF_le h]; exact hX.L_hole (by omega)
    · rw [X.zF_ge (by omega)]; exact hX.R_hole (by omega)
  face_inj := by
    intro k k' hk1 hk2 hk1' hk2' h
    by_cases h1 : k ≤ X.L.len <;> by_cases h2 : k' ≤ X.L.len
    · rw [X.zF_le h1, X.zF_le h2] at h
      have := hX.L_face_inj (by omega) (by omega) h
      omega
    · rw [X.zF_le h1, X.zF_ge (by omega)] at h
      exact absurd h (hX.LR_face (by omega) (by omega) (by omega))
    · rw [X.zF_ge (by omega), X.zF_le h2] at h
      exact absurd h.symm (hX.LR_face (by omega) (by omega) (by omega))
    · rw [X.zF_ge (by omega), X.zF_ge (by omega)] at h
      have := hX.R_face_inj (by omega) (by omega) h
      omega
  vert_inj := by
    intro k k' hk hk' h
    by_cases h1 : k < X.L.len <;> by_cases h2 : k' < X.L.len
    · rw [X.zV_lt h1, X.zV_lt h2] at h
      have := hX.L_vert_inj (i := X.L.len - 1 - k) (i' := X.L.len - 1 - k') (by omega) (by omega) h
      omega
    · rw [X.zV_lt h1, X.zV_ge (by omega)] at h
      exact absurd h (X.LR_vert (by omega) (by omega))
    · rw [X.zV_ge (by omega), X.zV_lt h2] at h
      exact absurd h.symm (X.LR_vert (by omega) (by omega))
    · have := X.R_len_pos
      have e1 : k - X.L.len < X.R.len := by omega
      have e2 : k' - X.L.len < X.R.len := by omega
      rw [X.zV_ge (by omega), X.zV_ge (by omega)] at h
      have := hX.R_vert_inj e1 e2 h
      omega
  inner := by
    intro k hk1 hk2 i
    by_cases h : k < X.L.len
    · rw [X.zV_lt h]; exact hX.L_inner (by omega) i
    · rw [X.zV_ge (by omega)]; exact hX.R_inner (by omega) i
  startS := by
    intro i hi
    have := X.hL
    rw [X.zV_lt (by omega)] at hi ⊢
    exact X.L_sector (by omega) hi
  stopS := by
    intro i hi
    have := X.R_len_pos
    have := X.hL
    rw [X.zV_ge (by omega)] at hi ⊢
    exact X.R_sector (by omega) hi
end Cfg
variable (C : E.ArcCtx)
include C
theorem exists_cfg : Nonempty C.Cfg := by
  obtain ⟨F, X₁, u, hF, hFg, hFq, hFu, hXu, hX₁, hfree⟩ := C.exists_avail
  have hu : τ.InStripD E.S u := AtV.inStripD E.hS hF hFu
  have hX₁s : τ.InStrip E.S X₁ := AtV.inStrip E.hS hu hXu
  obtain ⟨A⟩ := C.exists_fArm hX₁s
  obtain ⟨L, hLlen, hLv, -⟩ := A.cons hFu hXu hX₁
  obtain ⟨R⟩ := C.exists_gArm hF
  refine ⟨⟨F, hF, hFg, hFq, L, R, ?_, ?_⟩⟩
  · omega
  · rw [hLv]
    exact hfree
theorem exists_stripArc : Nonempty (E.StripArc C) := by
  classical
  have hex : ∃ N, ∃ X : C.Cfg, X.L.len + X.R.len = N := by
    obtain ⟨X⟩ := C.exists_cfg
    exact ⟨_, X, rfl⟩
  obtain ⟨X, hX⟩ := Nat.find_spec hex
  have hmin : X.IsMin := fun Y => by
    rw [hX]
    exact Nat.find_min' hex ⟨Y, rfl⟩
  exact ⟨Cfg.toStripArc hmin⟩
end ArcCtx
end SixData
end GNW.CMap.TorusCoords
end

-- === MOD 285: GNW.TorusSixArcProj ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
section ProjAux
variable {n : ℕ} {S : M.VFCurve n}
lemma proj_lGap_snd (hS : S.IsSimple) (k : ℤ) : (τ.lGap S k).2 = S.hOut := by
  show S.cut.face (M.α (S.outC (sIdx n k))) = S.cut.cornerFace (S.outC 0)
  rw [← VFCurve.cut_cornerFace_outC hS (sIdx n k) 0, CMap.cornerFace_eq, VFCurve.cut_α]
lemma proj_rGap_snd (hS : S.IsSimple) (T : ℤ × ℤ) (k : ℤ) : (τ.rGap S T k).2 = S.hIn := by
  show S.cut.face (M.σ (S.outC (sIdx n k))) = S.cut.cornerFace (S.inC 0)
  rw [← VFCurve.cut_cornerFace_inC hS (sIdx n k) 0, VFCurve.cut_cornerFace_inC_eq_face hS]
lemma proj_corner (hS : S.IsSimple) {X : τ.SFace S} {u : D × ℤ × ℤ}
    (hX : X.2 ≠ S.hOut ∧ X.2 ≠ S.hIn) (h : τ.AtV S X u) :
    ∃ q, SameSV S u q ∧ τ.scf S q = X ∧ τ.ccf S q = X := by
  obtain ⟨q, hq, hXq⟩ := h.cases
  have h2 : X.2 = S.cut.cornerFace q.1 := by
    rcases hXq with rfl | rfl
    · exact scf_snd q
    · exact ccf_snd q
  have hnc : ∀ i, q.1 ≠ S.inC i ∧ q.1 ≠ S.outC i := fun i =>
    ⟨fun hqi => hX.2 (by rw [h2, hqi]; exact VFCurve.cut_cornerFace_inC hS i 0),
      fun hqo => hX.1 (by rw [h2, hqo]; exact VFCurve.cut_cornerFace_outC hS i 0)⟩
  have he : τ.scf S q = τ.ccf S q := scf_eq_ccf hnc
  rcases hXq with rfl | rfl
  · exact ⟨q, hq, rfl, he.symm⟩
  · exact ⟨q, hq, he, rfl⟩
lemma proj_corner_of_not (X : τ.SFace S) {u : D × ℤ × ℤ} (hu : ∀ i, M.vert u.1 ≠ S.vertex i)
    (h : τ.AtV S X u) : ∃ q, SameSV S u q ∧ τ.scf S q = X ∧ τ.ccf S q = X := by
  obtain ⟨q, hq, hXq⟩ := h.cases
  have hqv : ∀ i, M.vert q.1 ≠ S.vertex i := fun i => by rw [← hq.vert]; exact hu i
  have he : τ.scf S q = τ.ccf S q := scf_eq_ccf (VFCurve.not_corner_of_vert_ne_all hqv)
  rcases hXq with rfl | rfl
  · exact ⟨q, hq, rfl, he.symm⟩
  · exact ⟨q, hq, he, rfl⟩
end ProjAux
lemma proj_up {Q K : Finset D} (hQ : M.IsFamily Q) {v : M.Vertex} (hK : ∀ d ∈ K, M.vert d = v)
    (h : ∑ d ∈ K, M.flow Q d = 1) : (∃ o ∈ Q, o ∈ K) ∧ ∀ e ∈ Q, M.α e ∉ K := by
  rw [flow_sum_eq_card_sub] at h
  have h1 := hQ.card_filter_out_le hK
  have hb : (K.filter fun d => M.α d ∈ Q).card = 0 := by omega
  obtain ⟨o, ho⟩ := Finset.card_pos.1 (by omega : 0 < (K.filter (· ∈ Q)).card)
  rw [Finset.mem_filter] at ho
  refine ⟨⟨o, ho.2, ho.1⟩, fun e he hαe => ?_⟩
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hb
  exact hb hαe (by rw [M.α_α']; exact he)
lemma proj_down {Q K : Finset D} (hQ : M.IsFamily Q) {v : M.Vertex} (hK : ∀ d ∈ K, M.vert d = v)
    (h : ∑ d ∈ K, M.flow Q d = -1) : (∀ o ∈ Q, o ∉ K) ∧ ∃ e ∈ Q, M.α e ∈ K := by
  rw [flow_sum_eq_card_sub] at h
  have h2 := hQ.card_filter_in_le hK
  have ha : (K.filter (· ∈ Q)).card = 0 := by omega
  obtain ⟨d, hd⟩ := Finset.card_pos.1 (by omega : 0 < (K.filter fun d => M.α d ∈ Q).card)
  rw [Finset.mem_filter] at hd
  refine ⟨fun o ho hoK => ?_, ⟨M.α d, hd.2, by rw [M.α_α']; exact hd.1⟩⟩
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at ha
  exact ha hoK ho
namespace SixData
variable {E : SixData τ}
namespace ArcCtx
variable (C : E.ArcCtx)
include C
theorem sum_flow_sector {P O : D × ℤ × ℤ} (hPO : SameSV E.S P O)
    (h : (∀ i, M.vert P.1 ≠ E.S.vertex i) ∨
      (∃ i, P.1 = E.S.outC i ∧ O.1 ∈ E.S.sector i) ∨
      (∃ i, O.1 = E.S.inC i ∧ M.vert P.1 = E.S.vertex i ∧ P.1 ∉ E.S.sector i ∧ P.1 ≠ E.S.inC i)) :
    ∑ d ∈ E.S.cut.sectorOf P.1 O.1, M.flow C.Q d =
      C.hQ (τ.ccf E.S O).1 - C.hQ (τ.scf E.S P).1 := by
  have hv : M.vert P.1 = M.vert O.1 := hPO.vert
  have hrot : ∀ c, C.hQ (τ.cover.cornerFace (M.σ c, P.2)) =
      C.hQ (τ.cover.cornerFace (c, P.2)) + M.flow C.Q (M.σ c) := fun c => C.hQh.rot (c, P.2)
  have hsum : ∀ {x y : D}, M.σ.SameCycle x y → ∑ d ∈ M.sectorOf x y, M.flow C.Q d =
      C.hQ (τ.cover.cornerFace (y, P.2)) - C.hQ (τ.cover.cornerFace (x, P.2)) := fun hxy =>
    M.sum_sectorOf_eq (f := M.flow C.Q) (Q := fun c => C.hQ (τ.cover.cornerFace (c, P.2))) hrot hxy
  have hO : (τ.ccf E.S O).1 = τ.cover.cornerFace (O.1, P.2) := by
    rw [ccf_fst]
    exact congrArg τ.cover.cornerFace (Prod.ext rfl hPO.1.symm)
  have hP : ∀ c, E.S.cut.σ P.1 = M.σ c → (τ.scf E.S P).1 = τ.cover.cornerFace (c, P.2) := by
    intro c hc
    show τ.cover.face (E.S.cut.σ P.1, P.2) = τ.cover.face (M.σ c, P.2)
    rw [hc]
  rw [hO]
  rcases h with hnot | ⟨i, hpo, ho⟩ | ⟨i, hoi, hpv, hps, hpi⟩
  · rw [VFCurve.cut_sectorOf_of_not hnot hv, hsum ((M.vert_eq_iff _ _).1 hv),
      hP P.1 (VFCurve.cut_σ_of_ne (VFCurve.not_corner_of_vert_ne_all hnot))]
  · have hc : E.S.cut.σ P.1 = M.σ (E.S.inC i) := by rw [hpo]; exact VFCurve.cut_σ_outC E.hS i
    rw [hpo, VFCurve.cut_sectorOf_outC_left E.hS i ho,
      hsum ((M.vert_eq_iff (E.S.inC i) O.1).1 (VFCurve.mem_sector_vert ho).symm), hP _ hc]
  · have hc : E.S.cut.σ P.1 = M.σ P.1 :=
      VFCurve.cut_σ_of_ne (VFCurve.not_corner_of_inC_part E.hS hpv hps hpi)
    rw [hoi, VFCurve.cut_sectorOf_inC_right E.hS i hpv hps hpi,
      hsum ((M.vert_eq_iff P.1 (E.S.inC i)).1 hpv), hP _ hc]
end ArcCtx
namespace StripArc
variable {C : E.ArcCtx}
lemma proj_one_le (A : E.StripArc C) : 1 ≤ A.m := by
  have := A.hp
  omega
lemma proj_snd_ne (A : E.StripArc C) {k : ℕ} (hk : k ≤ A.m) : (A.Z k).2 ≠ (A.Z (k + 1)).2 := by
  intro h
  have hm1 := A.proj_one_le
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · obtain ⟨j, hj⟩ := A.start
    have h1 : (A.Z 1).2 = E.S.hOut := by
      rw [show (A.Z 1).2 = (A.Z 0).2 from h.symm, hj, proj_lGap_snd E.hS]
    exact (A.hole 1 le_rfl hm1).1 h1
  · rcases Nat.lt_or_ge k A.m with hkm | hkm
    · have := A.face_inj k (k + 1) hk0 hk (by omega) (by omega) h
      omega
    · obtain rfl : k = A.m := le_antisymm hk hkm
      obtain ⟨j, hj⟩ := A.stop
      have h1 : (A.Z A.m).2 = E.S.hIn := by rw [h, hj, proj_rGap_snd E.hS]
      exact (A.hole A.m hm1 le_rfl).2 h1
lemma proj_corners (A : E.StripArc C) {k : ℕ} (hk : k ≤ A.m) :
    ∃ P O : D × ℤ × ℤ, SameSV E.S (A.V k) P ∧ SameSV E.S (A.V k) O ∧
      τ.scf E.S P = A.Z k ∧ τ.ccf E.S O = A.Z (k + 1) ∧
      ∑ d ∈ E.S.cut.sectorOf P.1 O.1, M.flow C.Q d = C.hQ (A.Z (k + 1)).1 - C.hQ (A.Z k).1 ∧
      (k = 0 → ∀ i, M.vert P.1 = E.S.vertex i → P.1 = E.S.outC i) ∧
      (k = A.m → ∀ i, M.vert O.1 = E.S.vertex i → O.1 = E.S.inC i) := by
  have hm1 := A.proj_one_le
  by_cases hv : ∀ i, M.vert (A.V k).1 ≠ E.S.vertex i
  ·
    obtain ⟨P, hP, hPZ, -⟩ := proj_corner_of_not (A.Z k) hv (A.atL k hk)
    obtain ⟨O, hO, -, hOZ⟩ := proj_corner_of_not (A.Z (k + 1)) hv (A.atR k hk)
    have hPv : ∀ i, M.vert P.1 ≠ E.S.vertex i := fun i => by rw [← hP.vert]; exact hv i
    refine ⟨P, O, hP, hO, hPZ, hOZ, ?_, fun _ i hi => absurd hi (hPv i),
      fun _ i hi => absurd (hO.vert.trans hi) (hv i)⟩
    have := C.sum_flow_sector (hP.symm.trans hO) (Or.inl hPv)
    rw [hOZ, hPZ] at this
    exact this
  push_neg at hv
  obtain ⟨i, hi⟩ := hv
  have hk0m : k = 0 ∨ k = A.m := by
    by_contra hc
    push_neg at hc
    exact A.inner k (Nat.pos_of_ne_zero hc.1) (lt_of_le_of_ne hk hc.2) i hi
  rcases hk0m with rfl | rfl
  ·
    have hsec := A.startS i hi
    have hr : τ.InStripD E.S (A.V 0) :=
      AtV.inStripD E.hS (A.inStrip 0 (Nat.zero_le _)) (A.atL 0 (Nat.zero_le _))
    have hP : SameSV E.S (A.V 0) (E.S.outC i, (A.V 0).2) :=
      sameSV_of_cut_vert rfl ((VFCurve.cut_vert_eq_outC_iff E.hS i _).2 hsec)
    obtain ⟨O, hO, -, hOZ⟩ := proj_corner E.hS (A.hole 1 le_rfl hm1) (A.atR 0 (Nat.zero_le _))
    obtain ⟨k0, hs0, -, hvals⟩ := C.lcopy_vals hr hsec
    obtain ⟨j, hj⟩ := A.start
    have h0 := (hvals (A.Z 0) (A.atL 0 (Nat.zero_le _))).2.2
    have h1 := (hvals (A.Z 1) (A.atR 0 (Nat.zero_le _))).2.2
    have hup : C.hQ (A.Z 1).1 = C.hQ (A.Z 0).1 + 1 := A.up 0 (Nat.zero_le _)
    have hZ0 : C.hQ (A.Z 0).1 = j := by rw [hj]; exact C.hQL j
    have hjk : j = k0 := by omega
    have hPZ : τ.scf E.S (E.S.outC i, (A.V 0).2) = A.Z 0 := by rw [hs0, hj, hjk]
    have hOs : O.1 ∈ E.S.sector i :=
      (VFCurve.cut_vert_eq_outC_iff E.hS i _).1
        (hO.cut_vert.symm.trans ((VFCurve.cut_vert_eq_outC_iff E.hS i _).2 hsec))
    refine ⟨(E.S.outC i, (A.V 0).2), O, hP, hO, hPZ, hOZ, ?_, fun _ i' hi' => ?_,
      fun h => absurd h (by omega)⟩
    · have := C.sum_flow_sector (hP.symm.trans hO) (Or.inr (Or.inl ⟨i, rfl, hOs⟩))
      rw [hOZ, hPZ] at this
      exact this
    · have : i = i' := E.hS.1 ((VFCurve.vert_outC E.S i).symm.trans hi')
      subst this
      rfl
  ·
    have hsec := A.stopS i hi
    have hr : τ.InStripD E.S (A.V A.m) :=
      AtV.inStripD E.hS (A.inStrip A.m (Nat.le_succ _)) (A.atL A.m le_rfl)
    have hcut : E.S.cut.vert (A.V A.m).1 = E.S.cut.vert (E.S.inC i) :=
      (VFCurve.cut_vert_eq_inC_iff E.hS i _).2 ⟨hi, hsec⟩
    have hO : SameSV E.S (A.V A.m) (E.S.inC i, (A.V A.m).2) := sameSV_of_cut_vert rfl hcut
    obtain ⟨P, hP, hPZ, -⟩ := proj_corner E.hS (A.hole A.m hm1 le_rfl) (A.atL A.m le_rfl)
    obtain ⟨k0, -, hc0, hvals⟩ := C.rcopy_vals hr hi hsec
    obtain ⟨j, hj⟩ := A.stop
    have h0 := (hvals (A.Z A.m) (A.atL A.m le_rfl)).2.2
    have h1 := (hvals (A.Z (A.m + 1)) (A.atR A.m le_rfl)).2.2
    have hdn := A.down A.m A.hp le_rfl
    have hZ : C.hQ (A.Z (A.m + 1)).1 = j + 1 := by rw [hj]; exact C.hQR j
    have hjk : j = k0 := by omega
    have hOZ : τ.ccf E.S (E.S.inC i, (A.V A.m).2) = A.Z (A.m + 1) := by rw [hc0, hj, hjk]
    have hPc := (VFCurve.cut_vert_eq_inC_iff E.hS i P.1).1 (hP.cut_vert.symm.trans hcut)
    have hPi : P.1 ≠ E.S.inC i := by
      intro h
      apply (A.hole A.m hm1 le_rfl).2
      rw [← hPZ, scf_snd, h]
      exact VFCurve.cut_cornerFace_inC E.hS i 0
    refine ⟨P, (E.S.inC i, (A.V A.m).2), hP, hO, hPZ, hOZ, ?_, fun h => absurd h.symm (by omega),
      fun _ i' hi' => ?_⟩
    · have := C.sum_flow_sector (hP.symm.trans hO) (Or.inr (Or.inr ⟨i, rfl, hPc.1, hPc.2, hPi⟩))
      rw [hOZ, hPZ] at this
      exact this
    · have : i = i' := E.hS.1 (show E.S.vertex i = E.S.vertex i' from hi')
      subst this
      rfl
theorem exists_cylArc (A : E.StripArc C) :
    ∃ CA : CylArc E.S, CA.bL = E.S.hOut ∧ CA.bR = E.S.hIn ∧
      ∃ p : ℕ, p < CA.m ∧ (∀ k : Fin (CA.m + 1), k.val ≤ p → CA.QUp C.Q k) ∧
        ∀ k : Fin (CA.m + 1), p < k.val → CA.QDown C.Q k := by
  have hm1 := A.proj_one_le
  choose P O hP hO hPZ hOZ hsum hstart hstop using
    fun k : Fin (A.m + 1) => A.proj_corners (Nat.lt_succ_iff.1 k.2)
  have hin : ∀ k : Fin (A.m + 1), E.S.cut.cornerFace (P k).1 = (A.Z k).2 := fun k => by
    rw [← hPZ k]
    exact (scf_snd _).symm
  have hout : ∀ k : Fin (A.m + 1), E.S.cut.cornerFace (O k).1 = (A.Z (k + 1)).2 := fun k => by
    rw [← hOZ k]
    exact (ccf_snd _).symm
  have hZ0 : (A.Z 0).2 = E.S.hOut := by
    obtain ⟨j, hj⟩ := A.start
    rw [hj, proj_lGap_snd E.hS]
  have hZm : (A.Z (A.m + 1)).2 = E.S.hIn := by
    obtain ⟨j, hj⟩ := A.stop
    rw [hj, proj_rGap_snd E.hS]
  have hinner : ∀ i : Fin A.m, E.S.cut.cornerFace (O i.castSucc).1 = (A.Z (i + 1)).2 :=
    fun i => hout i.castSucc
  let arc : E.S.cut.VFArc E.S.hOut E.S.hIn A.m :=
    { inC := fun k => (P k).1
      outC := fun k => (O k).1
      same_vertex := fun k => ((hP k).symm.trans (hO k)).2
      ne := fun k h => A.proj_snd_ne (Nat.lt_succ_iff.1 k.2)
        ((hin k).symm.trans ((congrArg E.S.cut.cornerFace h).trans (hout k)))
      start := (hin 0).trans hZ0
      stop := (hout (Fin.last A.m)).trans hZm
      same_face := fun i => (hinner i).trans (hin i.succ).symm }
  have hsimple : arc.IsSimple := by
    refine ⟨fun k k' h => ?_, fun i i' h => ?_, fun i => ?_, ?_⟩
    · apply Fin.ext
      exact A.vert_inj k k' (Nat.lt_succ_iff.1 k.2) (Nat.lt_succ_iff.1 k'.2)
        ((hP k).cut_vert.trans (h.trans (hP k').cut_vert.symm))
    · apply Fin.ext
      have hi := i.2
      have hi' := i'.2
      have := A.face_inj (i + 1) (i' + 1) (by omega) (by omega) (by omega) (by omega)
        ((hinner i).symm.trans (h.trans (hinner i')))
      omega
    · have hi := i.2
      have := A.hole (i + 1) (by omega) (by omega)
      exact ⟨fun h => this.1 ((hinner i).symm.trans h), fun h => this.2 ((hinner i).symm.trans h)⟩
    · exact fun h => VFCurve.cut_cornerFace_inC_ne_outC E.hS 0 0 h.symm
  refine ⟨⟨A.m, E.S.hOut, E.S.hIn, arc, hsimple, Or.inl ⟨rfl, rfl⟩, ?_, ?_, ?_⟩, rfl, rfl, A.p,
    A.hp, ?_, ?_⟩
  · intro k hk0 hkm i h
    exact A.inner k hk0 hkm i ((hP k).vert.trans h)
  · intro i h
    exact Or.inr (Or.inl (hstart 0 rfl i h))
  · intro i h
    exact Or.inl (hstop (Fin.last A.m) rfl i h)
  · intro k hk
    have hs : ∑ d ∈ E.S.cut.sectorOf (P k).1 (O k).1, M.flow C.Q d = 1 := by
      rw [hsum k, A.up k hk]
      ring
    exact proj_up C.hQf (fun d hd => VFCurve.vert_eq_of_cut_vert_eq (E.S.cut.vert_of_mem_sectorOf hd))
      hs
  · intro k hk
    have hs : ∑ d ∈ E.S.cut.sectorOf (P k).1 (O k).1, M.flow C.Q d = -1 := by
      rw [hsum k, A.down k hk (Nat.lt_succ_iff.1 k.2)]
      ring
    exact proj_down C.hQf
      (fun d hd => VFCurve.vert_eq_of_cut_vert_eq (E.S.cut.vert_of_mem_sectorOf hd)) hs
end StripArc
end SixData
end GNW.CMap.TorusCoords
end

-- === MOD 286: GNW.TorusSixArc ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
namespace TorusCoords
variable {τ : M.TorusCoords}
namespace SixData
variable (E : SixData τ)
theorem exists_peakArc (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) (hM : M.IsTorus)
    {Q : Finset D} {hQ : τ.cover.Face → ℤ} (hQf : M.IsFamily Q) (hQ1 : M.famCycles Q = {Q})
    (hQpos : PosCross E.S Q) (hQh : τ.IsHeight Q hQ) (hQL : ∀ k, hQ (τ.lGap E.S k).1 = k)
    (hQR : ∀ k, hQ (τ.rGap E.S E.a k).1 = k + 1)
    (hQlev : ∀ p : D × ℤ × ℤ, p.1 ∈ Q → τ.InStrip E.S (τ.sface E.S p) →
      τ.hR E.S E.a (τ.sface E.S p) = hQ (τ.sface E.S p).1 ∧
      τ.hR E.S E.a (τ.sface E.S (τ.cover.α p)) = hQ (τ.sface E.S (τ.cover.α p)).1) :
    ∃ CA : CylArc E.S, CA.bL = E.S.hOut ∧ CA.bR = E.S.hIn ∧
      ∃ p : ℕ, p < CA.m ∧ (∀ k : Fin (CA.m + 1), k.val ≤ p → CA.QUp Q k) ∧
        ∀ k : Fin (CA.m + 1), p < k.val → CA.QDown Q k := by
  let C : E.ArcCtx := ⟨hτ, hZ, Q, hQ, hQf, hQ1, hQpos, hQh, hQL, hQR, hQlev⟩
  obtain ⟨A⟩ := C.exists_stripArc
  exact A.exists_cylArc
end SixData
end TorusCoords
end GNW.CMap
end

-- === MOD 287: GNW.TorusSixLayout ===
section
open Equiv Function Fin.NatCast
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
namespace CylDisc
variable {CA : CylArc S} (CD : CylDisc CA)
theorem layout_of_ee (hbL : CA.bL = S.hOut) (hNw : CD.m' + 1 = CA.N)
    (hc : ∀ j : Fin (CD.m' + 1), CD.c (-j) = CA.ee j.val) : Nonempty CD.Layout := by
  classical
  have hN2 := CA.two_le_N
  have hr0 := CA.r0_le_N
  have hoL : CA.oL = true := by unfold CylArc.oL; simp [hbL]
  set N := CA.N with hNdef
  have hNpos : 0 < N := by omega
  let j₀ : Fin (CD.m' + 1) := ⟨(N - CA.r0) % N, by rw [hNw]; exact Nat.mod_lt _ hNpos⟩
  have key : ∀ t : ℕ, t < N → CD.c (-(j₀ + (t : Fin (CD.m' + 1)) * 1)) = CA.w t := by
    intro t ht
    rw [mul_one, hc]
    unfold CylArc.ee
    congr 1
    have hmod : ∀ A, A < 2 * N → A % N = if A < N then A else A - N := by
      intro A hA
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hv : (j₀ + (t : Fin (CD.m' + 1))).val = ((N - CA.r0) % N + t) % N := by
      rw [Fin.val_add, Fin.val_natCast]
      simp only [j₀, hNw]
      rw [Nat.mod_eq_of_lt ht]
    have h1 := hmod (N - CA.r0) (by omega)
    have h2 := hmod ((N - CA.r0) % N + t) (by split_ifs at h1 <;> omega)
    have h3 := hmod (CA.r0 + ((N - CA.r0) % N + t) % N) (by split_ifs at h1 h2 <;> omega)
    rw [hv, h3]
    split_ifs at h1 h2 ⊢ <;> omega
  have hNe : N = 2 * (CA.m + 1) + CA.lenL + CA.lenR := rfl
  refine ⟨⟨j₀, 1, Or.inl rfl, CA.lenR, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro t ht
    rw [key t (by omega)]
    unfold CylArc.w
    rw [if_pos ht]
  · intro t ht
    rw [key _ (by omega)]
    unfold CylArc.w
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    congr 2
    rw [show 2 * CA.m + 1 + CA.lenR - (CA.m + 1 + CA.lenR + t) = CA.m - t by omega]
  · intro t ht1 ht2
    rw [key t (by omega)]
    unfold CylArc.w
    rw [if_neg (by omega), if_pos ht2, hoL]
    exact ⟨_, rfl⟩
  · intro t ht1 ht2
    rw [key t (by omega)]
    unfold CylArc.w
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), hoL]
    exact ⟨_, rfl⟩
  · omega
end CylDisc
end GNW.CMap
end

-- === MOD 288: GNW.TorusSixMain ===
section
open Equiv Function Fin.NatCast
namespace GNW.CMap.TorusCoords
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem exists_mem_of_posCross {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ}
    {S : M.VFCurve n} {Q : Finset D} (h : PosCross S Q) (i : Fin (n + 1)) :
    ∃ d ∈ Q, M.vert d = S.vertex i := by
  classical
  by_contra hcon
  push_neg at hcon
  have h1 := h i
  have hle : ∑ d ∈ S.sector i, M.flow Q d ≤ 0 := by
    apply Finset.sum_nonpos
    intro d hd
    have hdQ : d ∉ Q := fun hdQ => hcon d hdQ (VFCurve.mem_sector_vert hd)
    unfold CMap.flow
    rw [if_neg hdQ]
    split_ifs <;> norm_num
  omega
theorem six_hamiltonian_core (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar)
    (ρ : G.RotationSystem) (hT : ρ.toCMap.IsTorus) {τ : ρ.toCMap.TorusCoords} (hτ : τ.IsGood)
    (hZ : τ.ZeroClassBd) (E : SixData τ)
    (hlay : ∀ CA : CylArc E.S, CA.bL = E.S.hOut → CA.bR = E.S.hIn →
      ∃ CD : CylDisc CA, Nonempty CD.Layout) :
    G.IsHamiltonian := by
  obtain ⟨Q, hQh, hQf, hQ1, hQpos, hIsH, hQL, hQR, hQlev⟩ := E.exists_levelCycle hτ hZ hT
  obtain ⟨CA, hbL, hbR, p, hpm, hup, hdown⟩ :=
    E.exists_peakArc hτ hZ hT hQf hQ1 hQpos hIsH hQL hQR hQlev
  have hZcyl : E.S.cut.IsSphere := cut_isSphere_of_tight hT hτ E.hA E.hS E.tight_A
  obtain ⟨CD, ⟨L⟩⟩ := hlay CA hbL hbR
  have hprof : ∀ k, CA.QUp Q k ∨ CA.QDown Q k := by
    intro k
    by_cases hk : k.val ≤ p
    · exact Or.inl (hup k hk)
    · exact Or.inr (hdown k (by omega))
  have hcross := CA.cross_of_profile E.hS hQf hQpos hprof
  have hQS : ∀ i, ∃ d ∈ Q, ρ.toCMap.vert d = E.S.vertex i := exists_mem_of_posCross hQpos
  have hsplit : ∃ d ∈ Q, CA.Split d := by
    obtain ⟨d, hd, hdv⟩ := hQS 0
    exact ⟨d, hd, Or.inl ⟨0, hdv⟩⟩
  obtain ⟨P, hlink, hfix, hsym, hP⟩ :=
    CD.exists_qLinkage ρ.toCMap_isSimple hZcyl hQf hQ1 hsplit hcross
  have hnc : P.NonCrossing := hlink.nonCrossing
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := CD.qSign_layout E.hS hbL hQf hQpos hpm hup hdown L
  have hpeak := CD.peak_not_both E.hS hQf hQ1 ⟨_, (hQS 0).choose_spec.1, 0,
    (hQS 0).choose_spec.2⟩ hQpos hfix hP hsym hpm L
  have hl : P.leaves.card ≤ 3 :=
    leaves_le_three_of_layout P (CD.qSign Q) hfix hsym L.j₀ L.dir L.dir_pm CA.m p L.nR hpm L.size
      s1 s2 s3 s4 s5 s6 s7 s8 hpeak
  exact CylDisc.six_hamiltonian_of_disc h4 hnp ρ E.hS hZcyl CD hQf hQ1 hQS
    (CA.onQ_of_profile E.hS hQf hQpos hprof) hcross hlink hfix hP hnc hl
end GNW.CMap.TorusCoords
end

-- === MOD 289: GNW.TorusSix ===
section
namespace GNW.CMap.TorusCoords
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem six_hamiltonian (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar)
    (ρ : G.RotationSystem) (hT : ρ.toCMap.IsTorus) {τ : ρ.toCMap.TorusCoords} (hτ : τ.IsGood)
    (hZ : τ.ZeroClassBd)
    {n : ℕ} (S : ρ.toCMap.VFCurve n) (hS : S.IsSimple) (hN : 1 ≤ n)
    {A B : Finset G.Dart} (hA : ρ.toCMap.IsFamily A) (hB : ρ.toCMap.IsFamily B)
    (hAk : (ρ.toCMap.famCycles A).card = n + 1) (hBk : (ρ.toCMap.famCycles B).card = n + 1)
    (hAc : ∀ C ∈ ρ.toCMap.famCycles A, det (τ.cls C) (τ.curveCls S) = 1)
    (hBc : ∀ C ∈ ρ.toCMap.famCycles B, det (τ.cls C) (τ.curveCls S) = 1)
    (hne : τ.cls A ≠ τ.cls B) :
    G.IsHamiltonian := by
  obtain ⟨E⟩ := SixData.exists_of hτ S hS hN hA hB hAk hBk hAc hBc hne
  refine six_hamiltonian_core h4 hnp ρ hT hτ hZ E fun CA hbL _ => ?_
  obtain ⟨CD⟩ := CA.exists_cylDisc E.hS
  exact ⟨CD, CD.layout_of_ee hbL CD.hN CD.c_eq⟩
end GNW.CMap.TorusCoords
end

open GNW CMap CMap.TorusCoords SimpleGraph

theorem OMA.solution : OMA.R_wp_grunbaum_nash_williams_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := @GNW.CMap.TorusCoords.six_hamiltonian
