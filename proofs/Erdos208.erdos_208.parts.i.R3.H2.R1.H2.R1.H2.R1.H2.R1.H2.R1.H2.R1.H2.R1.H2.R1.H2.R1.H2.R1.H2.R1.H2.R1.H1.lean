import OMAReductions.R_Erdos208_erdos_208_parts_i_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-
Erdős 208 (i) — Apache-2.0. Ported and reorganized for Lean 4.33.1.
Short-interval argument adapted from Max Guillabert, max-otc/crx-erdos-208,
Solution.lean, following Granville. The statement and the squarefree sequence
are imported from Formal Conjectures (Copyright 2025 The Formal Conjectures Authors).
Joint radical bound and its dependencies from OpenAI, openai/math, lean/OAI
@ 0a7d702ba75db81ba09de7600adeefcd637588c1, via the rational specialization
used in Peilin Liu's jsp-000737-lean @ 103c3009c4563e483cc3c9ae883917f01f048851
and the shared Erdos873 Lean 4.33.1 port. Arithmetic and tensor lemmas from
lefttosolve2/open-math-agents ABC.abc.variants.quality.R3 @ cdebf15c1181655de010ca6aef6ea326b82de276
(based on openai/math @ 25d68c071b4859f800ddbe07a3d51f37830104d2).
See the repository LICENSE. Original modules are indicated in the text.
-/

-- OAI.NumberTheory.ABC.Cost.TailResult
section
noncomputable section
namespace OAI.NumberTheory.ABC.Cost
open Fintype (card)
open Real (log exp)
variable (σ : Scale)
private def thresh := σ.beta * σ.n / 2
private def labelCost := 1001 * σ.n * σ.B
private def adjust := 2 * σ.n + thresh σ * (-σ.lam * σ.B)
private def vertical := labelCost σ + (σ.n * σ.B + σ.n * (σ.cmask * σ.B))
private theorem common_rate :
    thresh σ * (-σ.lam * σ.B) = σ.n * (-(σ.S ^ 185) / 2) := by
  have hs := σ.S_pos
  unfold thresh Scale.beta Scale.lam Scale.B
  field_simp
private theorem rate_with_labels :
    labelCost σ + thresh σ * (-σ.kappa * σ.B) ≤ thresh σ * (-σ.lam * σ.B) := by
  have hs := σ.one_le_S
  have spos : 0 < σ.S := zero_lt_one.trans_le hs
  have left :
      labelCost σ + thresh σ * (-σ.kappa * σ.B) =
      σ.n * (1001 * σ.S ^ 200 - σ.S ^ 201 / 2) := by
    unfold labelCost thresh Scale.beta Scale.kappa Scale.B
    field_simp
    ring
  rw [left, common_rate]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have mono : σ.S ^ 185 ≤ σ.S ^ 200 := pow_le_pow_right₀ hs (by norm_num)
  linarith only [mono, pow_nonneg spos.le 200,
    mul_le_mul_of_nonneg_right σ.hS (pow_nonneg spos.le 200)]
private theorem net_rate :
    3 - σ.S ^ 185 / 2 + (1002 * σ.S ^ 160 + σ.S ^ 180) + σ.S ^ 25 ≤ -(σ.S ^ 180) := by
  have hs := σ.one_le_S
  have mono (i j : ℕ) (h : i ≤ j) : σ.S ^ i ≤ σ.S ^ j := pow_le_pow_right₀ hs h
  linarith only [mono 0 180 (by norm_num), mono 25 180 (by norm_num),
    mono 160 180 (by norm_num), mono 181 185 (by norm_num),
    mul_le_mul_of_nonneg_right σ.hS (pow_nonneg (zero_le_one.trans hs) 180)]
private theorem net :
    adjust σ + σ.scene.t * vertical σ + log 2 + σ.scene.g * (σ.n * σ.S ^ 5)
    ≤ -(σ.n * σ.S ^ 180) := by
  have short_side :
      σ.scene.t * vertical σ = σ.n * (1002 * σ.S ^ 160 + σ.S ^ 180) := by
    have hs := σ.S_pos
    change (1 / σ.S ^ 40) * vertical σ = _
    unfold vertical labelCost Scale.B Scale.cmask
    field_simp
    ring
  rw [adjust, common_rate, short_side, show σ.scene.g = σ.S ^ 20 from rfl]
  have hn : (1 : ℝ) ≤ σ.n := by exact_mod_cast σ.hn
  linarith only [hn, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
    mul_le_mul_of_nonneg_left (net_rate σ) (Nat.cast_nonneg σ.n)]
private theorem budget (x : ℝ) {b v : ℝ} (haspect : v ≤ σ.n * σ.S ^ 5 + b) :
    adjust σ + (x + b) + σ.scene.t * vertical σ + log 2 + (b + σ.scene.g * v) ≤
      dist σ.scene.L σ.scene.M * x + dist σ.scene.A σ.scene.T * b - σ.n * σ.S ^ 180 := by
  rw [σ.scene.dist_LM, σ.scene.dist_AT]
  linarith only [net σ, mul_le_mul_of_nonneg_left haspect (zero_le_one.trans σ.scene.gone)]
variable {σ} {K : Type} [Field K] [NumberField K] (d : Data K σ)
    {p : ℕ} [Fact p.Prime] (r : d.Residue p)
end OAI.NumberTheory.ABC.Cost
end
end

-- OAI.NumberTheory.ABC.Cost.RestoreDecoder
section
section
noncomputable section
open OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open scoped Kronecker
namespace OAI.NumberTheory.ABC.Cost.Restore
variable {F : Type} [Field F]
variable {n : ℕ} {B V H d : Type}
private lemma sum_left {I : Type} (s : Finset I) (A : I → Matrix V B F) (P : Matrix H d F) :
    (∑ i ∈ s, A i) ⊗ₖ P = ∑ i ∈ s, A i ⊗ₖ P :=
  map_sum ((kroneckerBilinear (R := F)).flip P) A s
private lemma split_tail (minus plus : Fin n → Matrix V B F) (β : ℝ) :
    piKronecker minus =
    (∑ J : Finset (Fin n) with (J.card : ℝ) ≤ β * n,
      piKronecker (J.piecewise (minus - plus) plus)) + tail β minus plus := by
  rw [add_comm]
  have h := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun J : Finset (Fin n) => β * n < J.card)
    (fun J => piKronecker (J.piecewise (minus - plus) plus))
  simp only [not_lt] at h
  refine Eq.trans ?_ h.symm
  simpa only [piKroneckerMulti_apply, sub_add_cancel] using
    piKroneckerMulti.map_add_univ (minus - plus) plus
variable [Fintype V] [Fintype H]
def Robust (β : ℝ)
    (D : Matrix ((Fin n → B) × H) ((Fin n → V) × H) F) (π : Matrix B V F)
    (plus : Fin n → Matrix V B F) (P Q : Matrix H d F) : Prop :=
  ∀ (g : Fin n → Matrix V B F) (J : Finset (Fin n)), (J.card : ℝ) ≤ β * n →
    (∀ j ∉ J, g j = plus j) →
    D * (piKronecker g ⊗ₖ P) = piKronecker (fun j => π * g j) ⊗ₖ Q
lemma decode_minus [DecidableEq B]
    {β : ℝ} (hβ : 0 ≤ β)
    {D : Matrix ((Fin n → B) × H) ((Fin n → V) × H) F} {π : Matrix B V F}
    {minus plus : Fin n → Matrix V B F} (hm : ∀ j, π * minus j = 1)
    (hp : ∀ j, π * plus j = 1) {P Q : Matrix H d F}
    (rob : Robust β D π plus P Q) :
    D * (piKronecker minus ⊗ₖ P) = (1 ⊗ₖ Q) + D * (tail β minus plus ⊗ₖ P) := by
  have he : ((∅ : Finset (Fin n)).card : ℝ) ≤ β * n := by
    simpa using mul_nonneg hβ (Nat.cast_nonneg n)
  rw [split_tail minus plus β, add_kronecker, Matrix.mul_add, add_left_inj, sum_left,
    Matrix.mul_sum]
  refine (Finset.sum_eq_single_of_mem ∅
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩) ?_).trans ?_
  · intro J hJ hne
    rw [rob _ J (Finset.mem_filter.1 hJ).2
      (fun _ hj => Finset.piecewise_eq_of_notMem _ _ _ hj)]
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    rw [piKronecker_eq_zero _ (i := j), zero_kronecker]
    rw [Finset.piecewise_eq_of_mem _ _ _ hj, Pi.sub_apply, Matrix.mul_sub, hm, hp, sub_self]
  · rw [Finset.piecewise_empty, rob _ ∅ he (fun _ _ => rfl), funext hp, piKronecker_one]
variable {β : ℝ} {π : Matrix B V F}
lemma Robust.zero (D : Matrix ((Fin n → B) × H) ((Fin n → V) × H) F)
    (plus : Fin n → Matrix V B F) :
    Robust β D π plus (0 : Matrix H d F) 0 := by
  intro g J _ _
  rw [kronecker_zero, Matrix.mul_zero, kronecker_zero]
lemma restoring_decoder [Fintype B] [Fintype d] [DecidableEq d]
    {I J C : Type} {S : I → J → Matrix H d F} {first : J}
    {g : I → Fin n → C → Matrix V B F}
    (h : Decoder.HasDecode β S first π g)
    (target : I) (δ : Fin n → C) :
    ∃ D : Matrix ((Fin n → B) × H) ((Fin n → V) × H) F,
      (∀ i j, Robust β D π (fun k => g i k (δ k)) (S i first - S i j) 0) ∧
      Robust β D π (fun k => g target k (δ k)) (S target first) (S target first) := by
  classical
  obtain ⟨dec, hd⟩ := h target δ
  have hma (A : Matrix ((Fin n → B) × H) ((Fin n → B) × d) F)
      (B' : Matrix ((Fin n → B) × d) ((Fin n → V) × H) F)
      (C : Matrix ((Fin n → V) × H) ((Fin n → B) × d) F) :
      (A * B') * C = A * (B' * C) := by
    ext x y
    simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  refine ⟨(1 ⊗ₖ S target first) * dec, ?_, ?_⟩
  · intro i j P E hE hP
    exact (hma (1 ⊗ₖ S target first) dec (piKronecker P ⊗ₖ (S i first - S i j))).trans (by
      rw [(hd i P E hE hP).1 j, Matrix.mul_zero, kronecker_zero])
  · intro P E hE hP
    exact (hma (1 ⊗ₖ S target first) dec (piKronecker P ⊗ₖ S target first)).trans (by
      rw [(hd target P E hE hP).2 rfl, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one])
end OAI.NumberTheory.ABC.Cost.Restore
end

-- OAI.NumberTheory.ABC.Cost.RestoreRoute
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Cost.Restore
open OAI.NumberTheory.Transcendence.Tensor
open Matrix
open scoped Kronecker Classical
abbrev quad {S : Type} (A L M T : S) (α X Y δ : Type) : Layout S (α × X × Y × δ) :=
  (Layout.atom A α).prod ((Layout.atom L X).prod ((Layout.atom M Y).prod (.atom T δ)))
variable {F : Type} [CommSemiring F]
  {I J X Y α δ B V H d : Type} [Fintype V] [Fintype H]
  (m : X → α) (l : Y → δ)
  (U : B × X × (I × Y) × V → F)
  (P : I → J → Matrix H d F)
  (D : δ → Matrix (B × H) (V × H) F)
def route : ((α × X × (I × J × Y × d) × δ) × H) × B × B → F :=
  fun (((a, x, (i, j, y, k), e), r), p, q) =>
    if a = m x ∧ e = l y then
      (D e * ((of fun v p => U (p, x, (i, y), v)) ⊗ₖ P i j)) (q, r) (p, k)
    else 0
variable {S : Type} (A L M T : S)
lemma route_res [Finite B] [Finite X] [Finite I] [Finite Y] [Finite α] [Finite δ] :
    ((((quad A L M T B X (I × Y) V).prod (.wire A L α)).prod
      (.wire M T δ)).prod (.wire M T H)).Res
      (tmul (tmul (tmul U (wire α F)) (wire δ F)) (wire H F))
      (((quad A L M T α X (I × J × Y × d) δ).prod (.atom T H)).prod
        (.wire A T B))
      (route m l U P D) := by
  let Aux := ((((quad A L M T α X (I × J × Y × d) δ).prod (.atom T H)).prod
    (.wire A T B)).prod ((Layout.atom T (V × H)).prod (.atom M H)))
  let pull : ((((α × X × (I × J × Y × d) × δ) × H) × B × B) × (V × H) × H) → _ :=
    fun ((((a, x, (i, _, y, _), e), _), p, _), (v, t), u) =>
      ((((p, x, (i, y), v), (a, m x)), (l y, e)), (u, t))
  have hpull : Aux.Local
      ((((quad A L M T B X (I × Y) V).prod (.wire A L α)).prod
        (.wire M T δ)).prod (.wire M T H)) pull := by
    rintro s _ _ ⟨⟨⟨⟨ha, hx, hy, he⟩, _⟩, hp, _⟩, hvt, hu⟩
    exact ⟨⟨⟨⟨hp, hx, fun h => congrArg (fun z => (z.1, z.2.2.1)) (hy h),
        fun h => congrArg (fun z : V × H => z.1) (hvt h)⟩, ha, fun h => congrArg m (hx h)⟩,
      fun h => congrArg (fun z => l z.2.2.1) (hy h), he⟩,
      hu, fun h => congrArg (fun z : V × H => z.2) (hvt h)⟩
  have decode : Aux.At T
      (fun z => D z.1.1.1.2.2.2 (z.1.2.2, z.1.1.2) z.2.1) := by
    rintro _ _ ⟨⟨⟨⟨_, _, _, he⟩, hr⟩, _, hq⟩, hvt, _⟩
    dsimp only
    rw [he rfl, hr rfl, hq rfl, hvt rfl]
  have probe : Aux.At M
      (fun z => let w := z.1.1.1.2.2.1; P w.1 w.2.1 z.2.2 w.2.2.2) := by
    rintro _ _ ⟨⟨⟨⟨_, _, hy, _⟩, _⟩, _⟩, _, hu⟩
    dsimp only
    rw [hy rfl, hu rfl]
  refine Eq.mp (congrArg _ ?_)
    (Layout.res_pull_contract _ hpull (decode.pure.mul probe.pure))
  funext ⟨⟨⟨a, x, ⟨i, j, y, k⟩, e⟩, r⟩, p, q⟩
  rw [Fintype.sum_prod_type]
  simp only [pull, tmul_apply, wire, route]
  by_cases ha : a = m x
  · by_cases he : l y = e
    · rw [if_pos ⟨ha, he.symm⟩, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun vt _ => ?_
      rw [Finset.sum_eq_single_of_mem vt.2 (Finset.mem_univ _)
        (by intro u _ hne; rw [if_neg hne, mul_zero, zero_mul])]
      rw [if_pos ha, if_pos he, if_pos rfl, mul_one, mul_one, mul_one]
      exact mul_left_comm _ _ _
    · simp [he, Ne.symm he]
  · simp [ha]
end OAI.NumberTheory.ABC.Cost.Restore
end

-- OAI.NumberTheory.ABC.Cost.RestoreTest
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Cost.Restore
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open scoped Kronecker Classical
variable {F : Type} [Field F] {n : ℕ}
variable {I J X α δ B V H d : Type}
def IsStack (m : X → α) (l : X → δ) (R : I → Fin n → Matrix X X F)
    (P : I → J → Matrix H d F) (U : ((Fin n → α) × (Fin n → X) × ((I × J × (Fin n → X) × d)) × (Fin n → δ)) × H → F) : Prop :=
  ∀ a x i j y k e r, U ((a, x, (i, j, y, k), e), r) =
    if a = m ∘ x ∧ e = l ∘ y then
      (∏ t, R i t (y t) (x t)) * P i j r k
    else 0
lemma IsStack.zero (m : X → α) (l : X → δ) (R : I → Fin n → Matrix X X F) :
    IsStack m l R (fun _ (_ : J) => (0 : Matrix H d F)) 0 := by
  simp [IsStack]
def feed (f : α → Matrix V B F) (z : ((Fin n → α) × (Fin n → X) × ((I × J × (Fin n → X) × d)) × (Fin n → δ)) × H) (p : (Fin n → B)) (v : (Fin n → V)) : F :=
  piKronecker (f ∘ z.1.1) v p
def readKernel (D : ((Fin n → δ) → Matrix ((Fin n → B) × H) ((Fin n → V) × H) F)) (z : ((Fin n → α) × (Fin n → X) × ((I × J × (Fin n → X) × d)) × (Fin n → δ)) × H) (q : (Fin n → B)) (v : (Fin n → V)) (r : H) : F :=
  D z.1.2.2.2 (q, z.2) (v, r)
variable [Fintype V] [Fintype H] [DecidableEq B]
variable {m : X → α} {l : X → δ} {R : I → Fin n → Matrix X X F}
  {P Q : I → J → Matrix H d F}
  {f : α → Matrix V B F} {g : I → Fin n → δ → Matrix V B F}
  {β : ℝ} {π : Matrix B V F}
  {D : (Fin n → δ) → Matrix ((Fin n → B) × H) ((Fin n → V) × H) F}
lemma test_error {U U' : ((Fin n → α) × (Fin n → X) × ((I × J × (Fin n → X) × d)) × (Fin n → δ)) × H → F} (hU : IsStack m l R P U) (hU' : IsStack m l R Q U')
    (hβ : 0 ≤ β) (hf : ∀ a, π * f a = 1) (hg : ∀ i t c, π * g i t c = 1)
    (hd : ∀ e i j, Robust β (D e) π (fun t => g i t (e t)) (P i j) (Q i j)) :
    act (feed f) (readKernel D) U - tmul U' (wire ((Fin n → B)) F) =
      route (fun x => m ∘ x) (fun y => l ∘ y) (tailTensor β m l R f g) P D := by
  funext ⟨⟨⟨a, x, ⟨i, j, y, k⟩, e⟩, r⟩, p, q⟩
  simp only [Pi.sub_apply, act, feed, readKernel, tmul_apply, route, wire, hU _ _ _ _ _ _ _ _,
    hU' _ _ _ _ _ _ _ _]
  by_cases h : a = m ∘ x ∧ e = l ∘ y
  · simp only [if_pos h]
    let c := ∏ t, R i t (y t) (x t)
    have slice : (of fun v p => tailTensor β m l R f g (p, x, (i, y), v)) =
        c • tail β (f ∘ a) (fun t => g i t (e t)) := by
      rw [h.1, h.2]
      rfl
    rw [slice, smul_kronecker, Matrix.mul_smul, Matrix.smul_apply,
      eq_sub_of_add_eq' (decode_minus (minus := f ∘ a) hβ
        (fun _ => hf _) (fun _ => hg ..) (hd e i j)).symm]
    rw [smul_eq_mul, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      mul_sub, Finset.mul_sum]
    refine congrArg₂ _ (Finset.sum_congr rfl fun _ _ => ?_) ?_
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [mul_left_comm c, kroneckerMap_apply, mul_left_comm c]
    · rw [kroneckerMap_apply, Matrix.one_apply]
      by_cases hpq : p = q
      · rw [if_pos hpq, if_pos hpq.symm, mul_one, one_mul]
      · rw [if_neg hpq, if_neg (Ne.symm hpq), mul_zero, zero_mul, mul_zero]
  · simp [if_neg h]
end OAI.NumberTheory.ABC.Cost.Restore
end

-- OAI.NumberTheory.ABC.Cost.FocusPlay
section
namespace OAI.NumberTheory.ABC.Cost.Focus
open OAI.NumberTheory.Transcendence.Tensor
variable {S X B K : Type} {n : ℕ}
abbrev Output (n : ℕ) (X B : Type) :=
  FocusIdx (n + 1) X × B × B
abbrev scene (L : Layout S X) (M A T : S) (n : ℕ) (B : Type) :=
  (focal L M A T (n + 1)).prod (Layout.wire A T B)
noncomputable section
variable [CommRing K]
def word (U C : X → K) (k i : Fin (n + 1)) :=
  if i = k then C else U
def rest (U C : X → K) (k j : Fin (n + 1)) (x : Fin (n + 1) → X) : K :=
  ∏ i, word U C k (j.succAbove i) (x (j.succAbove i))
lemma markedTensor_split (U C : X → K) (k j : Fin (n + 1)) (x : Fin (n + 1) → X) :
    markedTensor (n + 1) U C (k, x) = word U C k j (x j) * rest U C k j x :=
  Fin.prod_univ_succAbove (fun i => word U C k i (x i)) j
lemma rest_hit (U C : X → K) (j : Fin (n + 1)) (x : Fin (n + 1) → X) :
    rest U C j j x = tpow U n (x ∘ j.succAbove) := by
  simp [rest, word, Fin.succAbove_ne]
def relabel [NeZero n] (j : Fin (n + 1)) : Fin (n + 1) → Fin n :=
  j.insertNth 0 id
lemma rest_miss [NeZero n] (U C : X → K) (k j : Fin (n + 1))
    (x : Fin (n + 1) → X) (h : k ≠ j) :
    rest U C k j x = markedTensor n U C (relabel j k, x ∘ j.succAbove) := by
  cases k using j.succAboveCases
  · exact (h rfl).elim
  · simp [rest, word, markedTensor, relabel]
section
variable (U C : X → K) (test : (X → K) → X × B × B → K)
def actual : Output n X B → K
  | (((k, x), a, t), bb) =>
    if a = t then test (word U C k a) (x a, bb) * rest U C k a x else 0
def term (j : Fin (n + 1)) (hit : Bool) (bad : X × B × B → K) :
    Output n X B → K
  | (((k, x), a, t), bb) =>
    if a = j ∧ t = j ∧ decide (k = j) = hit then
      bad (x j, bb) * rest U C k j x
    else 0
def flaw (p : Fin (n + 1) × Bool) : Output n X B → K :=
  term U C p.1 p.2
    (if p.2 then test C - tmul C (wire B K) else test U)
lemma sum_flaw :
    (∑ p : Fin (n + 1) × Bool, flaw U C test p) =
      actual U C test - tmul (focus (n + 1) U C) (wire B K) := by
  funext ⟨⟨⟨k, x⟩, a, t⟩, bb⟩
  rw [Finset.sum_apply, Fintype.sum_eq_single (a, decide (k = a))]
  · simp only [flaw, term, Pi.sub_apply, actual, tmul_apply, focus]
    rcases eq_or_ne k a with rfl | h
    · rw [markedTensor_split U C k k]
      by_cases h : t = k
      · simp [word, h]
        rw [sub_mul, mul_right_comm _ (wire B K bb)]
      · simp [h, Ne.symm h]
    · simp [h, Ne.symm h, word, eq_comm]
  · rintro ⟨j, hit⟩ ne
    simp only [flaw, term]
    refine if_neg ?_
    rintro ⟨rfl, _, eq⟩
    exact ne (Prod.ext rfl eq.symm)
end
section
variable (L : Layout S X) (M A T : S)
def mask (j : Fin (n + 1)) (hit : Bool) : Output n X B → K
  | (((k, _), a, t), _) =>
    (if a = j then 1 else 0) *
    (if t = j then 1 else 0) *
    (if decide (k = j) = hit then 1 else 0)
lemma mask_pure (j : Fin (n + 1)) (hit : Bool) :
    (scene L M A T n B).Pure (mask (K := K) j hit) := by
  let layout := scene L M A T n B
  have hA : layout.At A (fun y => if y.1.2.1 = j then 1 else (0 : K)) :=
    fun y z h => by dsimp only; rw [h.1.2.1 rfl]
  have hT : layout.At T (fun y => if y.1.2.2 = j then 1 else (0 : K)) :=
    fun y z h => by dsimp only; rw [h.1.2.2 rfl]
  have hM : layout.At M
      (fun y => if decide (y.1.1.1 = j) = hit then 1 else (0 : K)) :=
    fun y z h => by dsimp only; rw [h.1.1.1 rfl]
  exact (hA.pure.mul hT.pure).mul hM.pure
variable [Finite X] [Finite B]
variable (U C : X → K)
lemma res_term
    (j : Fin (n + 1)) (hit : Bool) (bad : X × B × B → K)
    {Z : Type} [Finite Z] {N : Layout S Z} {r : Z → K}
    (readout : Fin (n + 1) × (Fin (n + 1) → X) → Z)
    (hl : (wave L M (n + 1)).Local N readout)
    (hr : ∀ k x, decide (k = j) = hit → rest U C k j x = r (readout (k, x))) :
    ((L.prod (Layout.wire A T B)).prod N).Res (tmul bad r)
      (scene L M A T n B) (term U C j hit bad) := by
  let f : Output n X B → (X × B × B) × Z :=
    fun (((k, x), _, _), bb) => ((x j, bb), readout (k, x))
  have loc : (scene L M A T n B).Local ((L.prod (Layout.wire A T B)).prod N) f :=
    fun s _ _ h => ⟨⟨h.1.1.2 j, h.2⟩, hl s h.1.1⟩
  have eq : term U C j hit bad = fun y => tmul bad r (f y) * mask j hit y := by
    funext ⟨⟨⟨k, x⟩, a, t⟩, bb⟩
    by_cases h : decide (k = j) = hit
    · by_cases ht : t = j <;> simp [term, f, mask, h, hr k x h, ht]
    · simp [term, mask, h]
  rw [eq]
  exact Layout.res_pull_mul _ loc (mask_pure ..)
variable (test : (X → K) → X × B × B → K)
lemma res_hit (j : Fin (n + 1)) :
    ((L.prod (Layout.wire A T B)).prod (L.pow n)).Res
      (tmul (test C - tmul C (wire B K)) (tpow U n))
      (scene L M A T n B) (flaw U C test (j, true)) := by
  apply res_term L M A T U C j true _ (fun z => z.2 ∘ j.succAbove)
  · exact fun s _ _ h i => h.2 _
  · intro k x e; have := of_decide_eq_true e
    subst k
    exact rest_hit ..
lemma res_miss [NeZero n] (j : Fin (n + 1)) :
    ((L.prod (Layout.wire A T B)).prod (wave L M n)).Res
      (tmul (test U) (markedTensor n U C))
      (scene L M A T n B) (flaw U C test (j, false)) := by
  apply res_term L M A T U C j false _
    (fun z => (relabel j z.1, z.2 ∘ j.succAbove))
  · intro s y z h
    exact ⟨fun e => congrArg (relabel j) (h.1 e), fun _ => h.2 _⟩
  · exact fun k x e => rest_miss U C k j x (of_decide_eq_false e)
end
section
variable {H V : Type}
def replace (x : Fin (n + 1) → X × H) (t : Fin (n + 1)) (h : H)
    (i : Fin (n + 1)) : X × H :=
  ((x i).1, if i = t then h else (x i).2)
lemma replace_local {D : Layout S X} {T : S}
    {x x' : Fin (n + 1) → X × H} {t t' : Fin (n + 1)} {h h' : H} {s : S}
    (hx : ((D.prod (Layout.atom T H)).pow (n + 1)).rel s x x')
    (ht : s = T → t = t') (hh : s = T → h = h') :
    ((D.prod (Layout.atom T H)).pow (n + 1)).rel s (replace x t h) (replace x' t' h') := by
  intro i
  refine ⟨(hx i).1, fun e => ?_⟩
  simp only [replace, ht e, hh e, (hx i).2 e]
lemma rest_replace (U C : X × H → K) (k j : Fin (n + 1))
    (x : Fin (n + 1) → X × H) (h : H) :
    rest U C k j (replace x j h) = rest U C k j x := by
  simp [rest, replace, Fin.succAbove_ne]
variable (f : X × H → B → V → K) (g : X × H → B → V → H → K)
def feed :
    Output n (X × H) B × ((V × V) × H) →
      FocusIdx (n + 1) (X × H) × V × V
  | ((((k, x), a, t), _), (vv, h)) => (((k, replace x t h), a, t), vv)
def factorA : Output n (X × H) B × ((V × V) × H) → K
  | ((((_, x), a, _), bb), (vv, _)) => f (x a) bb.1 vv.1
def factorT : Output n (X × H) B × ((V × V) × H) → K
  | ((((_, x), _, t), bb), (vv, h)) => g (x t) bb.2 vv.2 h
variable {L : Layout S (X × H)} {A M T : S}
def jointly (L : Layout S (X × H)) (M A T : S) (n : ℕ) (B V : Type) :=
  (scene L M A T n B).prod ((Layout.wire A T V).prod (Layout.atom T H))
lemma feed_local (D : Layout S X) :
    let L := D.prod (Layout.atom T H)
    (jointly L M A T n B V).Local (scene L M A T n V) feed := by
  intro L s z z' hz
  have hc := hz.1.1.1
  have hp := hz.1.1.2
  exact ⟨⟨⟨hc.1, replace_local hc.2 hp.2 hz.2.2⟩, hp⟩, hz.2.1⟩
omit [CommRing K] in
lemma factorA_at (hf : L.At A f) :
    (jointly L M A T n B V).At A (factorA f) := by
  rintro ⟨⟨⟨⟨k, x⟩, a, t⟩, bb⟩, vv, h⟩ ⟨⟨⟨⟨k', x'⟩, a', t'⟩, bb'⟩, vv', h'⟩ hz
  have ef : f (x a) = f (x' a') := by
    have ea : a = a' := hz.1.1.2.1 rfl
    rw [ea]
    exact hf _ _ (hz.1.1.1.2 _)
  simp only [factorA]
  exact congr (congr ef (hz.1.2.1 rfl)) (hz.2.1.1 rfl)
omit [CommRing K] in
lemma factorT_at (hg : L.At T g) :
    (jointly L M A T n B V).At T (factorT g) := by
  rintro ⟨⟨⟨⟨k, x⟩, a, t⟩, bb⟩, vv, h⟩ ⟨⟨⟨⟨k', x'⟩, a', t'⟩, bb'⟩, vv', h'⟩ hz
  have eg : g (x t) = g (x' t') := by
    have et : t = t' := hz.1.1.2.2 rfl
    rw [et]
    exact hg _ _ (hz.1.1.1.2 _)
  simp only [factorT]
  exact congr (congr (congr eg (hz.1.2.2 rfl)) (hz.2.1.2 rfl)) (hz.2.2 rfl)
variable [Fintype V] [Fintype H]
lemma actual_eq (U C : X × H → K) (y : Output n (X × H) B) :
    actual U C (act f g) y =
      ∑ z, tmul (tmul (markedTensor (n + 1) U C) (wire (Fin (n + 1)) K)) (wire V K) (feed (y, z)) *
        (factorA f (y, z) * factorT g (y, z)) := by
  rcases y with ⟨⟨⟨k, x⟩, a, t⟩, bb⟩
  simp only [actual, Fintype.sum_prod_type, tmul_apply, feed, wire, factorA, factorT]
  rcases eq_or_ne a t with rfl | ne
  · simp [act, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Fintype.sum_eq_single v]
    · rw [if_pos rfl, markedTensor_split U C k a, rest_replace]
      simp only [replace, ↓reduceIte]
      ac_rfl
    · exact fun _ ne => if_neg (Ne.symm ne)
  · simp [ne]
lemma res_actual [Finite X]
    (shape : ∃ D : Layout S X, L = D.prod (Layout.atom T H))
    (hf : L.At A f) (hg : L.At T g)
    (U C : X × H → K) :
    (scene L M A T n V).Res
      (tmul (tmul (markedTensor (n + 1) U C) (wire (Fin (n + 1)) K)) (wire V K))
      (scene L M A T n B) (actual U C (act f g)) := by
  obtain ⟨D, rfl⟩ := shape
  rw [funext (actual_eq f g U C)]
  exact Layout.res_pull_contract _ (feed_local D)
    ((factorA_at f hf).pure.mul (factorT_at g hg).pure)
end
end
end OAI.NumberTheory.ABC.Cost.Focus
end

-- OAI.NumberTheory.ABC.Cost.FocusLower
section
namespace OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
noncomputable section
namespace Focus
variable {K X : Type} [Field K] {n : ℕ} {A M T : Plane}
  {L : Layout Plane X}
def block (U C : X → K) (j : Fin n) (y : FocusIdx n X) : K :=
  if y.1.1 = j then focus n U C y else 0
lemma blocks (U C : X → K) :
    focus n U C = ∑ j, block U C j := by
  funext y
  simp [Finset.sum_apply, block]
lemma block_ne {U C : X → K} {j : Fin n} {y : FocusIdx n X}
    (h : block U C j y ≠ 0) :
    y.1.1 = j ∧ y.2.1 = j ∧ y.2.2 = j := by
  rw [block, focus] at h
  split at h
  · rename_i e; subst j
    split at h
    · exact ⟨rfl, by assumption⟩
    · exact (h rfl).elim
  · exact (h rfl).elim
lemma isBlock (U C : X → K) :
    IsBlock {A, M, T} (focal L M A T n) (block U C) := by
  intro a ha i j y z hyz hy hz
  rcases block_ne hy with ⟨my, ay, ty⟩
  rcases block_ne hz with ⟨mz, az, tz⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · rw [← ay, ← az]; exact hyz.2.1 rfl
  · rw [← my, ← mz]; exact hyz.1.1 rfl
  · rw [← ty, ← tz]; exact hyz.2.2 rfl
def atTag (j : Fin (n + 1)) (z : (Fin n → X) × X) : FocusIdx (n + 1) X :=
  ((j, j.insertNth z.2 z.1), j, j)
lemma atTag_local (j : Fin (n + 1)) :
    ((L.pow n).prod L).Local (focal L M A T (n + 1)) (atTag j) := by
  intro a z z' h
  refine ⟨⟨fun _ => rfl, ?_⟩, fun _ => rfl, fun _ => rfl⟩
  intro i
  cases i using j.succAboveCases
  · simpa only [atTag, Fin.insertNth_apply_same] using h.2
  · rename_i t
    simpa only [atTag, Fin.insertNth_apply_succAbove] using h.1 t
lemma atTag_get (U C : X → K) (j : Fin (n + 1)) (z : (Fin n → X) × X) :
    tmul (tpow U n) C z = block U C j (atTag j z) := by
  simp only [tmul_apply, block, atTag, focus, ↓reduceIte, and_self, markedTensor]
  rw [Fin.prod_univ_succAbove _ j]
  simp [Fin.succAbove_ne, mul_comm]
end Focus
open Focus
theorem focus_lower
    {K X : Type} [Field K] [Finite X] {v : AbsoluteValue K ℝ}
    (P : PlanePrice v)
    {A M T : Plane} {s : Finset Plane} (hb : Bonus s {A, M, T})
    (n : ℕ) {L : Layout Plane X} (hs : (focal L M A T (n + 1)).supp ⊆ s)
    {U C : X → K} {u c : ℝ} (hu : P.val L U = ↑u) (hc : (↑c : WithBot ℝ) ≤ P.val L C) :
    ((n * u + c + Flat.width {A, M, T} * Real.log (n + 1) : ℝ) : WithBot ℝ) ≤
      P.val (focal L M A T (n + 1)) (focus (n + 1) U C) := by
  have gain (j : Fin (n + 1)) :
      ((n * u + c : ℝ) : WithBot ℝ) ≤
        P.val (focal L M A T (n + 1)) (block U C j) := by
    apply le_trans _ (P.val_le_of_pull (atTag_local j) (atTag_get U C j))
    rw [P.val_tmul, P.val_tpow, hu, WithBot.coe_add, ← nsmul_eq_mul, WithBot.coe_nsmul]
    exact add_le_add le_rfl hc
  rw [blocks]
  simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hb P hs (isBlock U C) gain
end
end OAI.NumberTheory.ABC.Cost
end

-- OAI.NumberTheory.ABC.Cost.FocusResult
section
namespace OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis NumberField
namespace Focus
variable {k : Type} [Field k]
variable {R : UpperPrice k} {n : ℕ} {s : Finset Plane} {A M T : Plane} {u fee err : ℝ}
lemma error [NeZero n]
    {X B : Type} [Finite X] [Finite B]
    {L : Layout Plane X} {U C : X → k}
    {test : (X → k) → X × B × B → k}
    (hs : s.Nonempty) (hsupp : (scene L M A T n B).supp ⊆ s)
    (hu : R.Cheap L U u) (hf : 0 ≤ fee)
    (hn : R.Cheap (wave L M n) (markedTensor n U C) (n * u + fee))
    (ha : R.Cheap (L.prod (Layout.wire A T B)) (test U) err)
    (hb : R.Cheap (L.prod (Layout.wire A T B))
      (test C - tmul C (wire B k)) err) :
    R.Cheap (scene L M A T n B)
      (actual U C test - tmul (focus (n + 1) U C) (wire B k))
      ((n * u + fee) + (err + Flat.width s * (Real.log (n + 1) + Real.log 2))) := by
  have terms (p : Fin (n + 1) × Bool) :
      R.Cheap (scene L M A T n B) (flaw U C test p) ((n * u + fee) + err) := by
    rw [add_comm _ err]
    rcases p with ⟨j, _ | _⟩
    · exact (ha.tmul hn).res (res_miss ..)
    · have power := (hu.tpow n).mono (le_add_of_nonneg_right hf)
      exact (hb.tmul power).res (res_hit ..)
  have allTerms := R.sum hs hsupp terms
  rw [sum_flaw, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
    Real.log_mul (by positivity) (by norm_num)] at allTerms
  rwa [← add_assoc]
lemma upper [NeZero n]
    {X H B V : Type} [Finite X] [Fintype H] [Finite B] [Fintype V]
    {L : Layout Plane (X × H)} {U C : X × H → k}
    (hs : s.Nonempty) (hsupp : (scene L M A T n B).supp ⊆ s)
    (shape : ∃ D : Layout Plane X, L = D.prod (Layout.atom T H))
    (hu : R.Cheap L U u) (hfee : 0 ≤ fee)
    (hn : R.Cheap (wave L M n) (markedTensor n U C) (n * u + fee))
    (hn' : R.Cheap (wave L M (n + 1)) (markedTensor (n + 1) U C) (((n + 1 : ℕ) : ℝ) * u + fee))
    (htest : HasTest R A T B V L U C err) :
    R.Cheap (scene L M A T n B)
      (tmul (focus (n + 1) U C) (wire B k))
      ((n * u + fee) + max
        (u + dist A T * Real.log (n + 1) + dist A T * Real.log (Nat.card V))
        (err + Flat.width s * (Real.log (n + 1) + Real.log 2)) +
        Flat.width s * Real.log 2) := by
  obtain ⟨f, g, hf, hg, huErr, hcErr⟩ := htest
  have tags := R.wire A T (Fin (n + 1))
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at tags
  have hactual := ((hn'.tmul tags).tmul (R.wire A T V)).res
    (res_actual f g shape hf hg U C)
  have reorg (x y : ℝ) :
      ((n + 1 : ℕ) : ℝ) * u + fee + x + y = (n * u + fee) + (u + x + y) := by
    push_cast; ring
  rw [reorg] at hactual
  have herror := error hs hsupp hu hfee hn huErr hcErr
  have both := hactual.sub herror hs hsupp
  rwa [sub_sub_cancel, ← add_max] at both
end Focus
theorem activation : Activation := by
  intro K k _ _ _ X H B V _ _ _ _ _ A M T s m L U C P R red u c fee err w d
    hm hA hM hT hbonus hshape hL hU hC hfee hMarked hRec hw hd htest
  obtain (_ | n) := m
  · omega
  have : NeZero n := ⟨by omega⟩
  have hs : s.Nonempty := ⟨_, hA⟩
  have hfocus := focal_supp (n + 1) hL hM hA hT
  have hsupp : (Focus.scene L M A T n B).supp ⊆ s :=
    (Layout.supp_prod ..).trans (Set.union_subset hfocus (FocusIdx.wire_supp hA hT))
  have coupons (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ n + 1) :
      R.Cheap (wave L M i) (markedTensor i (red ∘ U) (red ∘ C)) (i * u + fee) := by
    rw [← markedTensor_map]
    apply hRec.reduce
    rw [markedTensor_map]
    exact hMarked i hi hi'
  have upper := Focus.upper hs hsupp hshape (hRec.reduce hU.le) hfee
    (coupons n (by omega) (by omega))
    (coupons (n + 1) (by omega) le_rfl) htest
  rw [← focus_map] at upper
  have back := hRec.recover upper hs hfocus hA hT hw hd
  rw [focus_map] at back
  have lower := focus_lower P.toPrice hbonus n hfocus hU hC
  have both := (add_le_add lower le_rfl).trans back
  rw [← WithBot.coe_add, WithBot.coe_le_coe] at both
  rw [Nat.cast_add, Nat.cast_one]
  linear_combination both
end OAI.NumberTheory.ABC.Cost
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.StackTensor
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Data
open OAI.NumberTheory.ABC
open NumberField OAI.NumberTheory.Transcendence.Tensor
open Fintype (card)
open Real (log)
variable {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ)
public abbrev MinusN := Fin σ.n → d.Minus
public abbrev PlusN := Fin σ.n → d.Plus
public abbrev DN := Fin σ.n → d.D
public abbrev MLeg := Fin σ.N × d.Alt × d.DN × d.Col
public abbrev Base := d.MinusN × d.DN × d.MLeg × d.PlusN
public abbrev X := d.Base × d.Row
public def baseLayout : Layout Plane d.Base :=
  (Layout.atom σ.scene.A _).prod
    ((Layout.atom σ.scene.L _).prod
      ((Layout.atom σ.scene.M _).prod (.atom σ.scene.T _)))
public def layout : Layout Plane d.X :=
  d.baseLayout.prod (.atom σ.scene.T _)
public abbrev Blocks := Fin σ.N → d.Alt → Matrix d.Row d.Col (𝓞 K)
public def stack (z : d.Blocks) : d.X → 𝓞 K :=
  fun ((a, x, (i, l, y, c), b), r) =>
    if a = d.minus ∘ x ∧ b = d.plus ∘ y then
      (∏ j, d.R i j (y j) (x j)) * z i l r c
    else 0
public def old (j : ℕ) : d.Blocks :=
  fun i l => if i.val < j then d.probe i d.first - d.probe i l else 0
public def spike (target : Fin σ.N) (z : Matrix d.Row d.Col (𝓞 K)) : d.Blocks :=
  fun i l => if i = target ∧ l = d.first then z else 0
public def U (j : ℕ) : d.X → 𝓞 K :=
  d.stack (d.old j)
public def C (target : Fin σ.N) : d.X → 𝓞 K :=
  d.stack (d.spike target (d.probe target d.first))
public def P : ℝ :=
  dist σ.scene.A σ.scene.L * log (card d.MinusN) +
  dist σ.scene.L σ.scene.M * log (card d.DN) +
  dist σ.scene.M σ.scene.T * log (card d.PlusN) +
  dist σ.scene.M σ.scene.T * log (card d.Row)
lemma map_stack_apply {A : Type} [CommRing A] (f : 𝓞 K →+* A)
    (z : d.Blocks) (a x i l y c b r) :
    (f ∘ d.stack z) ((a, x, (i, l, y, c), b), r) =
      if a = d.minus ∘ x ∧ b = d.plus ∘ y then
        (∏ j, f (d.R i j (y j) (x j))) * f (z i l r c)
      else 0 := by
  simp only [Function.comp_apply, stack, apply_ite f, map_mul, map_prod, map_zero]
public def skeleton : Cost.Data K σ :=
  { d with
    toLooseProbeData := d.toProbeData.toLooseProbeData
    R := fun _ _ => 1
    det_ne := by simp
    small := by
      intro i j y x
      have := d.h_pos i
      have := σ.zeta_pos
      have hl : |((1 : Matrix d.D d.D ℤ) y x : ℝ)| ≤ 1 := by
        rw [Matrix.one_apply]
        split <;> simp
      exact hl.trans (Real.one_le_exp (by positivity)) }
lemma layout_supp : d.layout.supp ⊆ σ.scene.sites :=
  d.skeleton.layout_supp
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Data
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.DistinguishedTerm
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice
open OAI.NumberTheory.ABC
open OAI.NumberTheory.ABC.Cost hiding Data
open OAI.NumberTheory.ABC.Cost.MarkedBound (diff_abv size_bound)
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Arith NumberField
open Real (exp log)
open Data
section
variable {σ : Scale} {K : Type} [Field K] [NumberField K] (d : Data K σ)
public def distinguished (i : Fin σ.N) (a : d.Alt) : d.X → K :=
  (algebraMap (𝓞 K) K) ∘ d.stack (d.spike i (d.probe i a))
lemma price_difference (i : Fin σ.N) (a : d.Alt)
    (H : ColdPrice K) (m : ℕ) :
    H.val (wave d.layout σ.scene.M m)
        (markedTensor m ((algebraMap (𝓞 K) K) ∘ d.U i.val) (distinguished d i d.first - distinguished d i a)) ≤
      ↑((m : ℝ) * H.real d.layout ((algebraMap (𝓞 K) K) ∘ d.U (i.val + 1))) := by
  let tag (b : Bool) (j : Fin σ.N) (l : d.Alt) : d.Alt :=
    if b then
      if j = i ∧ l = d.first then a else d.first
    else if j.val < i.val then l else d.first
  have old_tag (j : Fin σ.N) (l : d.Alt) :
      d.old (i.val + 1) j (tag false j l) = d.old i.val j l := by
    simp only [old, tag, Bool.false_eq_true, ↓reduceIte]
    by_cases hj : j.val < i.val
    · rw [if_pos (Nat.lt_succ_of_lt hj), if_pos hj, if_pos hj]
    · rw [if_neg hj, if_neg hj, sub_self, ite_self]
  have new_tag (j : Fin σ.N) (l : d.Alt) :
      d.old (i.val + 1) j (tag true j l) =
        d.spike i (d.probe i d.first) j l - d.spike i (d.probe i a) j l := by
    by_cases h : j = i ∧ l = d.first
    · rcases h with ⟨rfl, rfl⟩
      simp [old, spike, tag]
    · simp [old, spike, tag, h]
  apply markedTensor_price_le (f := fun
    (b, ((α, x, (j, l, y, c), δ), r)) ↦ ((α, x, (j, tag b j l, y, c), δ), r))
  ·
    rintro s ⟨b, ⟨_, _, m₁, _⟩, _⟩ ⟨b', ⟨_, _, m₂, _⟩, _⟩
      ⟨hb, ⟨hα, hx, hm, hδ⟩, hr⟩
    refine ⟨⟨hα, hx, fun e => ?_, hδ⟩, hr⟩
    obtain rfl : b = b' := hb e
    obtain rfl : m₁ = m₂ := hm e
    rfl
  · rintro ⟨⟨α, x, ⟨j, l, y, c⟩, δ⟩, r⟩
    rw [U, U, map_stack_apply, map_stack_apply, old_tag]
  · rintro ⟨⟨α, x, ⟨j, l, y, c⟩, δ⟩, r⟩
    rw [Pi.sub_apply, distinguished, distinguished, U,
      map_stack_apply, map_stack_apply, map_stack_apply, new_tag]
    split
    · rw [Matrix.sub_apply, map_sub, mul_sub]
    · exact sub_self _
lemma abv_le {x : 𝓞 K} {r : ℝ}
    (v : Place K) (hx : ∀ w : InfinitePlace K, w x ≤ exp r) :
    v.abv x ≤ exp (Gauge.arch v r) := by
  cases v with
  | inf v =>
    rw [Gauge.arch_eq (by simp)]
    exact hx v
  | fin v =>
    have hv : ¬ (Place.fin v).IsInf := by simp
    rw [Gauge.arch_eq_zero hv, Real.exp_zero]
    exact FinPlace.abv_le_one v x
lemma transport_abv (v : Place K) (i : Fin σ.N) (y x : d.DN) :
    v.abv (∏ j, (d.R i j (y j) (x j) : K)) ≤
      exp (Gauge.arch v (σ.zeta * d.h i / 4)) := by
  rw [map_prod]
  refine (Finset.prod_le_prod (fun _ _ => v.abv.nonneg _) (fun j _ =>
    abv_le v (d.small i j (y j) (x j)))).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_nat_mul, ← Gauge.arch_const_mul]
  have hn : (σ.n : ℝ) ≠ 0 := (Nat.cast_pos (α := ℝ)).mpr σ.n_pos |>.ne'
  congr 2
  field_simp
lemma stack_abv (v : Place K) (z : d.Blocks) (cost : ℝ)
    (h : ∀ i a r c, v.abv ((algebraMap (𝓞 K) K) (z i a r c)) ≤
      exp (cost - Gauge.arch v (σ.zeta * d.h i / 4)))
    (x : d.X) :
    v.abv (((algebraMap (𝓞 K) K) ∘ d.stack z) x) ≤ exp cost := by
  obtain ⟨⟨α, x, ⟨i, a, y, c⟩, δ⟩, r⟩ := x
  rw [map_stack_apply]
  split
  · rw [map_mul]
    refine (mul_le_mul (transport_abv d v i y x) (h i a r c) (v.abv.nonneg _)
      (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, add_sub_cancel]
  · simpa using (Real.exp_pos cost).le
lemma distinguished_abv (v : Place K) (i : Fin σ.N) (a : d.Alt) (g : ℝ)
    (h : ∀ r c, v.abv (d.probe i a r c : K) ≤ exp g) :
    ∀ x, v.abv (distinguished d i a x) ≤ exp (g + Gauge.arch v (σ.zeta * d.h i / 4)) := by
  apply stack_abv d
  intro j l r c
  rw [spike]
  split
  · rename_i he
    obtain rfl := he.1
    rw [add_sub_cancel_right]
    exact h r c
  · simp only [Matrix.zero_apply, map_zero]
    exact (Real.exp_pos _).le
lemma old_abv (v : Place K) (i : Fin σ.N) (m : ℕ)
    (hm : 1 ≤ m) (hm' : m ≤ σ.mstar) :
    ∀ x, v.abv (((algebraMap (𝓞 K) K) ∘ d.U i.val) x) ≤
      exp (Gauge.arch v (σ.zeta * d.h i / 4 / m)) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  apply stack_abv d
  intro j a r c
  rw [old]
  split
  · rename_i hj
    rw [Matrix.sub_apply, map_sub]
    refine (diff_abv d.toProbeData.toLooseProbeData j a v r c).trans ?_
    rw [Real.exp_le_exp, ← Gauge.arch_sub]
    apply Gauge.arch_mono v
    rw [le_sub_iff_add_le, le_div_iff₀ hm0]
    calc
      _ ≤ (4 * d.h j) * m :=
        mul_le_mul_of_nonneg_right (by
          have : σ.zeta * d.h j ≤ 1 * d.h j :=
            mul_le_mul_of_nonneg_right σ.zeta_le_one (d.h_pos j).le
          linarith only [this, d.h_pos j]) hm0.le
      _ ≤ σ.zeta * (σ.separation * d.h j) / 4 := by
        have : 16 * (m : ℝ) ≤ σ.zeta * σ.separation := by
          rw [Scale.separation, mul_add, mul_one, mul_div_cancel₀ _ σ.zeta_pos.ne']
          linarith only [show (m : ℝ) ≤ σ.mstar by exact_mod_cast hm', hm0, σ.zeta_pos]
        linarith only [mul_le_mul_of_nonneg_right this (d.h_pos j).le]
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (d.h_sep j i hj) σ.zeta_pos.le) (by norm_num)
  · simp only [Matrix.zero_apply, map_zero]
    exact (Real.exp_pos _).le
lemma markedTensor_cost (v : Place K) (i : Fin σ.N) (m : ℕ)
    (hm : 1 ≤ m) (hm' : m ≤ σ.mstar)
    (a : d.Alt) (g : ℝ) (h : ∀ r c, v.abv (d.probe i a r c : K) ≤ exp g)
    (x : Fin m × (Fin m → d.X)) :
    v.abv (markedTensor m ((algebraMap (𝓞 K) K) ∘ d.U i.val) (distinguished d i a) x) ≤
      exp (g + Gauge.arch v (σ.zeta * d.h i / 2)) := by
  refine (markedTensor_abv m ?_ (old_abv d v i m hm hm')
    (distinguished_abv d v i a g h) x).trans_eq ?_
  · exact Gauge.arch_nonneg v (by have := σ.zeta_pos; have := d.h_pos i; positivity)
  rw [add_assoc, ← Gauge.arch_const_mul, mul_div_cancel₀ _ (Nat.cast_pos.mpr hm).ne',
    ← Gauge.arch_add]
  congr 3
  ring
lemma price_first (i : Fin σ.N) (H : ColdPrice K) (ht : d.Tall (threshold σ))
    (menu : HeightPrice.Menu H) (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ σ.mstar) :
    H.val (wave d.layout σ.scene.M m)
        (markedTensor m ((algebraMap (𝓞 K) K) ∘ d.U i.val) (distinguished d i d.first)) ≤
      ↑((m : ℝ) * H.real d.layout ((algebraMap (𝓞 K) K) ∘ d.U (i.val + 1)) +
        (Flat.width σ.scene.sites + 1) * 300 / σ.zeta) := by
  obtain ⟨f, light, mean, small⟩ := d.saving i
  have size : 16 + 8 * log (Nat.card (Fin m × (Fin m → d.X))) ≤ σ.zeta * d.h i :=
    size_bound d.skeleton ht i m hm hm'
  refine menu (h := d.h i) σ.scene.sites_nonempty
    (wave_supp m d.layout_supp σ.scene.M_mem)
    σ.zeta_pos σ.zeta_le_one ?_ ?_
    (light.add (Gauge.light_arch (σ.zeta * d.h i / 2))) ?_ ?_ ?_
  · exact le_trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _))) size
  · rw [le_div_iff₀ (by norm_num), mul_comm]
    exact le_trans (le_add_of_nonneg_left (by norm_num)) size
  · rw [Gauge.mean_add light (Gauge.light_arch _), Gauge.mean_arch]
    linarith only [mean]
  · intro v x
    refine (markedTensor_cost d v i m hm hm' _ _ (d.upper i d.first v) x).trans ?_
    rw [Real.exp_le_exp, ← Gauge.arch_add]
    apply Gauge.arch_mono
    linarith only [d.h_pos i, mul_le_mul_of_nonneg_right σ.zeta_le_one (d.h_pos i).le]
  · intro v
    obtain ⟨a, ha⟩ := small v
    refine ⟨_, price_difference d i a H m, fun x => ?_⟩
    rw [markedTensor_sub, sub_sub_cancel]
    exact markedTensor_cost d v i m hm hm' a (f v) ha x
end
public theorem markedTensorBound (σ : Scale) :
    ∃ h₀ : ℝ,
    ∀ {K : Type} [Field K] [NumberField K]
      (d : Data K σ) (H : ColdPrice K),
      d.Tall h₀ → HeightPrice.Menu H →
      H.real d.layout (algebraMap _ K ∘ d.U σ.N) -
        H.real d.layout (algebraMap _ K ∘ d.U 1) ≤ 100 * σ.n * σ.B →
      ∃ i : Fin σ.N, 1 ≤ i.val ∧
        ∀ m : ℕ, 1 ≤ m → m ≤ σ.mstar →
          H.val (wave d.layout σ.scene.M m)
              (markedTensor m (algebraMap _ K ∘ d.U i.val) (algebraMap _ K ∘ d.C i)) ≤
            ↑((m : ℝ) * H.real d.layout (algebraMap _ K ∘ d.U i.val) + markingCost σ) := by
  refine ⟨threshold σ, ?_⟩
  intro K _ _ d H ht menu hf
  obtain ⟨i, hi, hstep⟩ := markedTensor_pigeonhole (N := σ.N) σ.one_le_nB
    (by rw [← mul_assoc]; exact Nat.le_ceil _)
    (fun j => H.real d.layout (algebraMap _ K ∘ d.U j))
    (by rw [← mul_assoc]; exact hf)
  refine ⟨i, hi, fun m hm hm' => (price_first d i H ht menu m hm hm').trans ?_⟩
  rw [WithBot.coe_le_coe, markingCost, ← add_assoc]
  exact add_le_add_left (hstep m (Nat.cast_nonneg _) (by
    rw [← mul_assoc (100 : ℝ)]
    exact (Nat.cast_le.mpr hm').trans σ.mstar_le)) _
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Decodability
section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Data
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open NumberField OAI.NumberTheory.Transcendence.MatrixApprox
open Fintype (card)
open scoped Kronecker
variable {K : Type} [Field K] [NumberField K] {σ : Scale}
namespace Residue
variable {d : Data K σ} {p : ℕ} [Fact p.Prime] (r : d.Residue p)
lemma card_B_le : card r.B ≤ card r.V := by
  obtain ⟨a⟩ := (inferInstance : Nonempty d.Minus)
  calc
    _ = (r.π * r.Fminus a).rank := by rw [r.proj_minus, Matrix.rank_one]
    _ ≤ r.π.rank := Matrix.rank_mul_le_left _ _
    _ ≤ card r.V := Matrix.rank_le_card_width _
lemma left_inv_first_red (i : Fin σ.N) :
    ∃ B : Matrix d.Col d.Row (ZMod p), B * (d.probe i d.first).map r.red = 1 := by
  obtain ⟨m⟩ := (inferInstance : Nonempty (Fin σ.n → d.Plus))
  obtain ⟨D, hD⟩ := r.decode i m
  have hsmall : ((∅ : Finset (Fin σ.n)).card : ℝ) ≤ σ.beta * σ.n := by
    simp only [Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ σ.S := le_trans (by norm_num : (0 : ℝ) ≤ 10 ^ 10) σ.hS
    unfold Scale.beta
    positivity
  have h := (hD i (fun j => r.Fplus i j (m j)) ∅ hsmall (by intros; rfl)).2 rfl
  simp only [r.proj_plus, piKronecker_one, Matrix.one_kronecker_one] at h
  exact leftInverse_of_kronecker h
end Residue
variable (d : Data K σ)
lemma left_inv_first (h : d.Decodable) (i : Fin σ.N) :
    ∃ B : Matrix d.Col d.Row K,
      B * (d.probe i d.first).map (algebraMap (𝓞 K) K) = 1 := by
  obtain ⟨_, hf⟩ := h
  obtain ⟨p, hp, r, -⟩ := hf.exists
  obtain ⟨_, hB⟩ := r.left_inv_first_red i
  exact leftInverse_detect (i := algebraMap (𝓞 K) K)
    (ZMod.ringHom_surjective r.red) Subtype.val_injective hB
lemma left_inv_diff (h : d.Decodable) (i : Fin σ.N) (l : d.Alt) (hl : l ≠ d.first) :
    ∃ B : Matrix d.Col d.Row K,
      B * (d.probe i d.first - d.probe i l).map (algebraMap (𝓞 K) K) = 1 := by
  obtain ⟨B, hB⟩ := d.left_inv_first h i
  rw [Matrix.map_sub]
  case hf => exact map_sub _
  refine leftInverse_sub ?_ hB
  intro r
  simp only [Matrix.map_apply]
  by_cases hz : ∀ c, d.probe i d.first r c = 0
  · exact Or.inl (by simp only [hz, map_zero, implies_true])
  · obtain ⟨c, hc⟩ := not_forall.mp hz
    exact Or.inr (by simp only [d.disjoint i l hl r c hc, map_zero, implies_true])
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Data
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.UniformBounds
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Data
open NumberField OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.MatrixApprox
open OAI.NumberTheory.ABC
open OAI.NumberTheory.ABC.Cost.StackBound hiding transport transport_inv block copied inRange
variable {K : Type} [Field K] [NumberField K] {σ : Scale}
public structure InRange (d : Data K σ) (H : ColdPrice K) (z : d.X → 𝓞 K) : Prop where
  ne : algebraMap (𝓞 K) K ∘ z ≠ 0
  lower : d.P - 3 * σ.n * σ.S ^ 120 ≤ H.real d.layout (algebraMap (𝓞 K) K ∘ z)
  upper : H.real d.layout (algebraMap (𝓞 K) K ∘ z) ≤ d.P
private def transport (d : Data K σ) (i : Fin σ.N) : Matrix d.DN d.DN K :=
  piKronecker fun j => (d.R i j).map (algebraMap (𝓞 K) K)
private lemma transport_inv (d : Data K σ) (i : Fin σ.N) :
    ∃ q : Matrix d.DN d.DN K, q * transport d i = (1 : Matrix d.DN d.DN K) := by
  apply IsUnit.exists_left_inv
  apply isUnit_piKronecker
  intro j
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  change ((algebraMap (𝓞 K) K).mapMatrix _).det ≠ 0
  rw [← RingHom.map_det]
  have inj : Function.Injective (algebraMap (𝓞 K) K) := Subtype.val_injective
  exact (map_ne_zero_iff _ inj).mpr (d.det_ne i j)
private lemma block (d : Data K σ)
    (z : d.Blocks) (i : Fin σ.N) (l : d.Alt)
    (hp : ∃ q : Matrix d.Col d.Row K, q * (z i l).map (algebraMap (𝓞 K) K) = 1) :
    Block (algebraMap (𝓞 K) K ∘ d.stack z)
      (fun x : d.DN => d.minus ∘ x) (fun y : d.DN => d.plus ∘ y)
      (transport d i) ((z i l).map (algebraMap (𝓞 K) K))
      (fun y c => (i, l, y, c)) where
  entry _ _ _ _ _ _ := by
    rw [d.map_stack_apply]
    split <;> rfl
  bal_in := balanced_pi d.even_minus
  bal_out := balanced_pi d.even_plus
  card_eq := rfl
  full_transport := drop_dec (transport_inv d i)
  full_probe := drop_dec hp
private lemma copied (d : Data K σ) (z : d.Blocks) :
    Copied (algebraMap (𝓞 K) K ∘ d.stack z) (fun x : d.DN => d.minus ∘ x) := by
  rintro a x ⟨i, l, y, c⟩ b r
  rw [d.map_stack_apply]
  split
  · rename_i h; exact fun _ => h.1
  · exact fun h => (h rfl).elim
private lemma inRange (d : Data K σ) (H : ColdPrice K)
    (z : d.Blocks) (i : Fin σ.N) (l : d.Alt)
    (hp : ∃ q : Matrix d.Col d.Row K, q * (z i l).map (algebraMap (𝓞 K) K) = 1) :
    d.InRange H (d.stack z) := by
  obtain ⟨up, lo⟩ := stackBound H.toPrice
    σ.scene.A σ.scene.L σ.scene.M σ.scene.T _ _ (copied d z)
  specialize lo (mirror σ.scene) (block d z i l hp)
  have value :
      benchmark σ.scene.A σ.scene.L σ.scene.M σ.scene.T d.MinusN d.DN d.PlusN d.Row = d.P :=
    bench_eq d.skeleton
  rw [value] at up lo
  have hne : algebraMap (𝓞 K) K ∘ d.stack z ≠ 0 := by
    intro h
    rw [h, H.val_zero] at lo
    exact WithBot.coe_ne_bot (bot_unique lo)
  rw [H.val_eq_real _ hne, WithBot.coe_le_coe] at up lo
  exact ⟨hne, le_trans (sub_le_sub_left (fee_loss d.skeleton) _) lo, up⟩
public theorem inRange_both (d : Data K σ) (H : ColdPrice K) (dec : d.Decodable) :
    (∀ j, 0 < j → d.InRange H (d.U j)) ∧
    ∀ i, d.InRange H (d.C i) := by
  constructor
  · intro j hj
    have hN : 0 < σ.N := Nat.ceil_pos.mpr (Real.exp_pos _)
    let i : Fin σ.N := ⟨0, hN⟩
    obtain ⟨l, hl⟩ := d.another
    apply inRange d H (d.old j) i l
    rw [Data.old, if_pos (show i.val < j from hj)]
    exact d.left_inv_diff dec i l hl
  · intro i
    apply inRange d H (d.spike i (d.probe i d.first)) i d.first
    rw [Data.spike, if_pos ⟨rfl, rfl⟩]
    exact d.left_inv_first dec i
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Data
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Tail
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice
open OAI.NumberTheory.ABC OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ABC.Cost hiding Data
open Fintype (card)
open Real (log exp)
variable {σ : Scale} {K : Type} [Field K] [NumberField K] (d : Data K σ)
    {p : ℕ} [Fact p.Prime] (r : d.Residue p)
private abbrev stack :=
  tailTensor σ.beta d.minus d.plus (fun i j => (d.R i j).map r.red)
    r.Fminus r.Fplus
private theorem horizontal_rank (hN : σ.N ≤ exp (labelCost σ)) :
    (hcut (stack d r)).rank ≤
      exp (adjust σ + (log (card d.DN) + log (card (Fin σ.n → r.B)))) := by
  have hlabels : card (Fin σ.N) * exp (thresh σ * (-σ.kappa * σ.B)) ≤
      exp (thresh σ * (-σ.lam * σ.B)) := by
    refine le_trans (mul_le_mul_of_nonneg_right (by simpa using hN :
      (card (Fin σ.N) : ℝ) ≤ exp (labelCost σ)) (Real.exp_pos _).le) ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (rate_with_labels σ)
  have hlam : -σ.lam * σ.B ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr σ.lam_pos.le) σ.B_pos.le
  have hkappa : -σ.kappa * σ.B ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr σ.kappa_pos.le) σ.B_pos.le
  have hthresh : 2 * thresh σ ≤ σ.beta * σ.n := by rw [thresh]; exact le_of_eq (by ring)
  have rank_bound := rank_hcut_tail σ.beta d.minus d.plus
    (fun i j => (d.R i j).map r.red) r.Fminus r.Fplus hlam hkappa hthresh hlabels r.split
  rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by positivity)]
  simpa only [stack, adjust, OAI.NumberTheory.Transcendence.MatrixApprox.LowRank, Data.DN,
    Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, mul_pow]
    using rank_bound
private theorem vertical_rank (hN : σ.N ≤ exp (labelCost σ)) :
    (vcut (stack d r)).rank ≤ exp (vertical σ) := by
  unfold stack
  refine le_trans (rank_vcut_tail ..) ?_
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_pow, vertical, Real.exp_add, Real.exp_nat_mul]
  gcongr
  · exact Real.le_exp_of_log_le d.size_minus
  · exact Real.le_exp_of_log_le d.size_plus
public theorem aspect :
    log (card (Fin σ.n → r.V)) ≤ σ.n * σ.S ^ 5 + log (card (Fin σ.n → r.B)) := by
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, ← mul_add]
  exact mul_le_mul_of_nonneg_left r.aspect (Nat.cast_nonneg _)
public theorem tailBound
    (R : UpperPrice (ZMod p)) {w : ℝ} {n : ℕ}
    (mid : R.HasMid w n) (hw : 2 ≤ w)
    (hn : Nat.card (TailIdx σ.n (Fin σ.N) d.D r.B r.V) ≤ n) :
    R.Cheap
      ((Layout.atom σ.scene.A _).prod
        ((Layout.atom σ.scene.L _).prod
          ((Layout.atom σ.scene.M _).prod (.atom σ.scene.T _))))
      (tailTensor σ.beta d.minus d.plus (fun i j => (d.R i j).map r.red)
        r.Fminus r.Fplus)
      (dist σ.scene.L σ.scene.M * log (card d.DN) +
        dist σ.scene.A σ.scene.T * log (card (Fin σ.n → r.B)) - σ.n * σ.S ^ 180) := by
  have ht : 0 ≤ σ.scene.t :=
    one_div_nonneg.mpr (pow_nonneg σ.S_pos.le _)
  have hN : σ.N ≤ exp (labelCost σ) := Real.le_exp_of_log_le σ.log_N_le
  exact (R.cheap_rectangle σ.scene ht mid hw hn
    (horizontal_rank d r hN) (vertical_rank d r hN)).mono
    (budget σ _ (aspect d r))
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.SingleTest
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice
open OAI.NumberTheory.ABC
open OAI.NumberTheory.ABC.Cost hiding Data
open Restore NumberField OAI.NumberTheory.Transcendence.Tensor
variable {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ)
  {p : ℕ} [Fact p.Prime] (r : d.Residue p)
private lemma isStack (z : d.Blocks) :
    IsStack d.minus d.plus (fun i t => (d.R i t).map r.red)
      (fun i j => (z i j).map r.red) (r.red ∘ d.stack z) := by
  intro a x i j y k e h
  rw [d.map_stack_apply]
  split_ifs <;> rfl
private lemma cheap_error (R : UpperPrice (ZMod p))
    {w : ℝ} {n : ℕ} (mid : R.HasMid w n) (hw : 2 ≤ w)
    (hn : Nat.card (TailIdx σ.n (Fin σ.N) d.D r.B r.V) ≤ n)
    {P Q : Fin σ.N → d.Alt → Matrix d.Row d.Col (ZMod p)}
    {U U' : d.X → ZMod p}
    (hU : IsStack d.minus d.plus (fun i t => (d.R i t).map r.red) P U)
    (hU' : IsStack d.minus d.plus (fun i t => (d.R i t).map r.red) Q U')
    (D : d.PlusN → Matrix ((Fin σ.n → r.B) × d.Row) ((Fin σ.n → r.V) × d.Row) (ZMod p))
    (hd : ∀ e i j, Robust σ.beta (D e) r.π (fun t => r.Fplus i t (e t)) (P i j) (Q i j)) :
    R.Cheap (d.layout.prod (.wire σ.scene.A σ.scene.T (Fin σ.n → r.B)))
      (act (feed r.Fminus) (readKernel D) U - tmul U' (wire (Fin σ.n → r.B) (ZMod p)))
      (d.P + dist σ.scene.A σ.scene.T * Real.log (Nat.card (Fin σ.n → r.B)) -
        σ.n * σ.S ^ 180) := by
  have hβ : 0 ≤ σ.beta := by unfold Scale.beta; positivity
  rw [test_error hU hU' hβ r.proj_minus r.proj_plus hd]
  have ht := tailBound d r R mid hw hn
  have ht1 := R.tmul' ht (R.wire σ.scene.A σ.scene.L d.MinusN)
  have ht2 := R.tmul' ht1 (R.wire σ.scene.M σ.scene.T d.PlusN)
  have ht3 := R.tmul' ht2 (R.wire σ.scene.M σ.scene.T d.Row)
  refine R.mono' (R.res' ht3 (route_res ..)) ?_
  simp only [Nat.card_eq_fintype_card, Data.P]
  exact le_of_eq (by abel)
public theorem cheapTest
    (R : UpperPrice (ZMod p)) {w : ℝ} {n : ℕ}
    (mid : R.HasMid w n) (hw : 2 ≤ w)
    (hn : Nat.card (TailIdx σ.n (Fin σ.N) d.D r.B r.V) ≤ n)
    (target : Fin σ.N) :
    HasTest R σ.scene.A σ.scene.T (Fin σ.n → r.B) (Fin σ.n → r.V) d.layout
      (r.red ∘ d.U target.val) (r.red ∘ d.C target)
      (d.P + dist σ.scene.A σ.scene.T * Real.log (Nat.card (Fin σ.n → r.B)) -
        σ.n * σ.S ^ 180) := by
  choose D hD using restoring_decoder r.decode target
  refine ⟨feed r.Fminus, readKernel D, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    funext p v
    unfold feed
    rw [hxy.1.1 rfl]
  · intro x y hxy
    funext q v u
    unfold readKernel
    rw [hxy.1.2.2.2 rfl, hxy.2 rfl]
  · have z : tmul (0 : d.X → ZMod p) (wire (Fin σ.n → r.B) (ZMod p)) = 0 := by
      funext x
      simp
    rw [← sub_zero (act _ _ _), ← z]
    refine cheap_error d r R mid hw hn (isStack d r (d.old target.val))
      (IsStack.zero _ _ _) D ?_
    intro e i j
    unfold Data.old
    split
    · rw [Matrix.map_sub (hf := r.red.map_sub)]
      exact (hD e).1 i j
    · rw [Matrix.map_zero (h := r.red.map_zero)]
      exact Robust.zero _ _
  · have hc := isStack d r (d.spike target (d.probe target d.first))
    refine cheap_error d r R mid hw hn hc hc D ?_
    intro e i j
    unfold Data.spike
    split
    · next h => rw [h.1]; exact (hD e).2
    · rw [Matrix.map_zero (h := r.red.map_zero)]
      exact Robust.zero _ _
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Residue
section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Data
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField OAI.NumberTheory.Transcendence.Tensor Filter
variable {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ)
theorem select_residue (hd : d.Decodable)
    {H : ColdPrice K} (hH : Recovery H) (w : ℝ)
    {X : Type} [Finite X] (L : Layout Plane X) (F : X → 𝓞 K) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (r : d.Residue p)
      (R : UpperPrice (ZMod p)) (b : ℕ),
      R.Recovers w b H r.red L F ∧
      Nat.card X * Nat.card (Fin σ.n → r.B) ^ 2 ≤ b ∧
      Nat.card (TailIdx σ.n (Fin σ.N) d.D r.B r.V) ≤ b := by
  obtain ⟨e, he⟩ := hd
  let c := σ.N * (Nat.card d.D ^ σ.n)^2
  obtain ⟨p, ⟨hp, r, hr⟩, recov, hx, hc⟩ :=
    (he.and_eventually ((hH L F w (1 + e * σ.n * 2)).and
      ((eventually_ge_atTop (Nat.card X)).and (eventually_ge_atTop c)))).exists
  obtain ⟨R, hR⟩ := recov r.red
  have hv : Nat.card r.V ≤ p ^ e := by rwa [Nat.card_eq_fintype_card]
  have hb : Nat.card r.B ≤ p ^ e := by
    rw [Nat.card_eq_fintype_card]
    exact r.card_B_le.trans hr
  refine ⟨p, hp, r, R, _, hR, ?_, ?_⟩
  · simpa only [Nat.card_fun, Nat.card_fin, pow_add, pow_one, pow_mul] using
      Nat.mul_le_mul hx (Nat.pow_le_pow_left (Nat.pow_le_pow_left hb σ.n) 2)
  · calc
      _ = c * (Nat.card r.B ^ σ.n * Nat.card r.V ^ σ.n) := by
        simp only [TailIdx, Nat.card_prod, Nat.card_fun, Nat.card_fin, c, pow_two]
        ac_rfl
      _ ≤ p * ((p ^ e)^σ.n * (p ^ e)^σ.n) :=
        Nat.mul_le_mul hc (Nat.mul_le_mul (Nat.pow_le_pow_left hb _) (Nat.pow_le_pow_left hv _))
      _ = _ := by simp only [pow_add, pow_one, pow_mul, pow_two]
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Data
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Obstruction
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice
open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ABC.Cost hiding NoTransport
open Real (log)
private lemma price_growth {σ : Scale} {P y x : ℝ}
    (hy : y ≤ P) (hx : P - 3 * σ.n * σ.S ^ 120 ≤ x) :
    y - x ≤ 100 * σ.n * σ.B := by
  have := σ.S_gt_one.le
  calc
    _ ≤ 3 * σ.n * σ.S ^ 120 := by linear_combination hy + hx
    _ ≤ _ := by unfold Scale.B; gcongr <;> norm_num
public theorem noTransport (prices : HeightPrice.HasPrice) : NoTransport := by
  intro σ
  obtain ⟨h₀, pick⟩ := markedTensorBound σ
  refine ⟨h₀, ?_⟩
  intro K _ _ d tall decodes
  obtain ⟨H, menu, pf⟩ := prices K
  have recover : Recovery H := recovery_of_productFormulaAt H pf
  obtain ⟨hU, hC⟩ := d.inRange_both H decodes
  obtain ⟨i, ipos, fee⟩ := pick d H tall menu
    (price_growth (hU _ σ.N_pos).upper (hU 1 zero_lt_one).lower)
  specialize hU i.val ipos
  specialize hC i
  obtain ⟨p, hp, r, R, b, back, focalSize, tailSize⟩ :=
    d.select_residue decodes recover (max 2 (Flat.width σ.scene.sites))
      (focal d.layout σ.scene.M σ.scene.A σ.scene.T σ.mstar)
      (focus σ.mstar (d.U i.val) (d.C i))
  have testOK := cheapTest d r R back.mid (le_max_left ..) tailSize i
  have size :
      log (Nat.card (Fin σ.n → r.V)) ≤
        σ.n * σ.S ^ 5 + log (Nat.card (Fin σ.n → r.B)) := by
    simpa only [Nat.card_eq_fintype_card] using aspect d r
  refine (Final.mismatch σ hU.upper size).not_ge ?_
  refine activation σ.mstar_gt_one σ.scene.A_mem σ.scene.M_mem σ.scene.T_mem σ.scene.bonus
    ⟨d.baseLayout, rfl⟩ d.layout_supp (H.val_eq_real _ hU.ne) ?_ ?_ fee
    back (le_max_right ..) focalSize testOK
  · rw [H.val_eq_real _ hC.ne]
    exact WithBot.coe_le_coe.mpr hC.lower
  · have := H.width_nonneg _ σ.scene.sites_nonempty
    have := σ.zeta_pos
    unfold markingCost
    positivity
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice
end


theorem OMA.solution : OMA.R_Erdos208_erdos_208_parts_i_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.noTransport
