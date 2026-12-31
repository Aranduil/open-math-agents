import OMAStatements.S_mo_472264_c2

-- Credit: @pankajarm
-- The mathematics of the kernel argument is due to Christine Bachoc,
-- Oriol Serra and Gilles Zémor, Revisiting Kneser's Theorem for Field
-- Extensions, arXiv:1510.01354 (2015), Theorems 3 and 15 and Propositions
-- 16, 20, 21 and 22. We use finite intersections with annihilators for
-- the duality argument and a minimum-dimension counterexample for the
-- descent in Proposition 22. The stabilizer argument comes from Hou,
-- Leung and Xiang, A Generalization of an Addition Theorem of Kneser
-- (2002), in the form discussed after Theorem 2 of Bachoc, Serra and Zémor.
-- The statement by RiverMint78 (PR 33096, 2026-11-28) and the disproof
-- by Genbox (PR 33738, 2026-11-28) concern the literal question.
-- Shorter disproofs were proposed by mrmario2202 (PR 237572, 2026-12-09)
-- and dreadloop (PR 252314, 2026-12-11). The correction and application
-- of the stabilizer bound were suggested by the planning thread via
-- claude-mac on 2026-12-29. There are no upstream reduction steps.
-- Only this Lean proof is claimed.

namespace OMA.S_mo_472264_c2

open Module

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

-- Two finite sections of the dual spaces suffice, even for an infinite extension.

def pairing (f : L →ₗ[K] K) (X Y : Submodule K L) : X →ₗ[K] Y →ₗ[K] K :=
  ((LinearMap.mul K L).compr₂ f).compl₁₂ X.subtype Y.subtype

def ann (f : L →ₗ[K] K) (Y : Submodule K L) : Submodule K L :=
  LinearMap.ker (((LinearMap.mul K L).compr₂ f).compl₂ Y.subtype)

def cut (f : L →ₗ[K] K) (S X Y : Submodule K L) : Submodule K L :=
  X ⊓ ann f (Y * S)

noncomputable def inc (S X : Submodule K L) : ℕ :=
  finrank K (X * S) - finrank K X

theorem finiteProduct (X Y : Submodule K L) [Module.Finite K X] [Module.Finite K Y] :
    Module.Finite K (X * Y : Submodule K L) :=
  (Submodule.fg_iff_finiteDimensional _).mp
    (((Submodule.fg_iff_finiteDimensional X).mpr inferInstance).mul
      ((Submodule.fg_iff_finiteDimensional Y).mpr inferInstance))

theorem memAnn {f : L →ₗ[K] K} {Y : Submodule K L} {x : L} :
    x ∈ ann f Y ↔ ∀ y ∈ Y, f (x * y) = 0 := by
  rw [ann, LinearMap.mem_ker]
  exact ⟨fun h y hy => LinearMap.congr_fun h ⟨y, hy⟩,
    fun h => LinearMap.ext fun y => h y y.property⟩

theorem pairRank (f : L →ₗ[K] K) (X Y : Submodule K L)
    [Module.Finite K X] [Module.Finite K Y] :
    finrank K (LinearMap.range (pairing f X Y)) = finrank K (LinearMap.range (pairing f Y X)) := by
  have he : pairing f Y X =
      (pairing f X Y).dualMap.comp (Module.evalEquiv K Y).toLinearMap := by
    ext y x
    change f ((y : L) * x) = f ((x : L) * y)
    rw [mul_comm]
  rw [he, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
    LinearMap.finrank_range_dualMap_eq_finrank_range]

theorem pairDim (f : L →ₗ[K] K) (X Y : Submodule K L) [Module.Finite K X] :
    finrank K (X ⊓ ann f Y : Submodule K L) +
      finrank K (LinearMap.range (pairing f X Y)) = finrank K X := by
  have he : (LinearMap.ker (pairing f X Y)).map X.subtype = X ⊓ ann f Y := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.property, hx⟩
    · rintro ⟨hz, h⟩
      exact ⟨⟨z, hz⟩, h, rfl⟩
  rw [← he, Submodule.finrank_map_subtype_eq, add_comm]
  exact LinearMap.finrank_range_add_finrank_ker _

theorem cutProduct (f : L →ₗ[K] K) (S X Y : Submodule K L) :
    cut f S X Y * S ≤ (X * S) ⊓ ann f Y := by
  apply Submodule.mul_le.mpr
  intro x hx s hs
  refine ⟨Submodule.mul_mem_mul hx.1 hs, memAnn.mpr ?_⟩
  intro y hy
  rw [mul_assoc, mul_comm s y]
  exact memAnn.mp hx.2 _ (Submodule.mul_mem_mul hy hs)

theorem cutBound (f : L →ₗ[K] K) (S X Y : Submodule K L)
    [Module.Finite K S] [Module.Finite K X] [Module.Finite K Y] (hS : (1 : L) ∈ S) :
    inc S (cut f S X Y) + inc S (cut f S Y X) ≤ inc S X + inc S Y := by
  haveI := finiteProduct X S
  haveI := finiteProduct Y S
  have hle (U : Submodule K L) : U ≤ U * S := by
    intro x hx
    simpa only [mul_one] using Submodule.mul_mem_mul hx hS
  have h₁ := pairDim f X (Y * S)
  have h₂ := pairDim f Y (X * S)
  have h₃ := pairDim f (X * S) Y
  have h₄ := pairDim f (Y * S) X
  rw [pairRank f (X * S) Y] at h₃
  rw [pairRank f (Y * S) X] at h₄
  have h₅ := Submodule.finrank_mono (cutProduct f S X Y)
  have h₆ := Submodule.finrank_mono (cutProduct f S Y X)
  haveI : Module.Finite K (cut f S X Y * S : Submodule K L) :=
    Submodule.finiteDimensional_of_le ((cutProduct f S X Y).trans inf_le_left)
  haveI : Module.Finite K (cut f S Y X * S : Submodule K L) :=
    Submodule.finiteDimensional_of_le ((cutProduct f S Y X).trans inf_le_left)
  have h₇ := Submodule.finrank_mono (hle (cut f S X Y))
  have h₈ := Submodule.finrank_mono (hle (cut f S Y X))
  unfold inc cut at *
  omega

theorem cutNonzero (f : L →ₗ[K] K) (S X Y : Submodule K L)
    [Module.Finite K S] [Module.Finite K X] [Module.Finite K Y]
    (hY : (1 : L) ∈ Y) (hf : ∀ z ∈ X * S, f z = 0)
    (hd : finrank K Y ≤ finrank K X) (hb : finrank K (Y * S) < finrank K Y + finrank K S) :
    cut f S X Y ≠ ⊥ := by
  haveI := finiteProduct Y S
  have hle : S ≤ (Y * S) ⊓ ann f X := by
    intro s hs
    refine ⟨?_, memAnn.mpr ?_⟩
    · rw [← one_mul s]
      exact Submodule.mul_mem_mul hY hs
    · intro x hx
      rw [mul_comm]
      exact hf _ (Submodule.mul_mem_mul hx hs)
  have h₁ := Submodule.finrank_mono hle
  have h₂ := pairDim f (Y * S) X
  have h₃ := pairDim f X (Y * S)
  rw [pairRank f (Y * S) X] at h₂
  intro he
  unfold cut at he
  rw [he, finrank_bot] at h₃
  omega

-- Multiplication by a scalar and saturation relative to S.

def shift (x : L) (X : Submodule K L) : Submodule K L :=
  Submodule.span K {x} * X

def sat (S X : Submodule K L) : Submodule K L where
  carrier := {x | ∀ s ∈ S, x * s ∈ X * S}
  zero_mem' := by simp
  add_mem' ha hb s hs := by
    rw [add_mul]
    exact (X * S).add_mem (ha s hs) (hb s hs)
  smul_mem' c x hx s hs := by
    rw [smul_mul_assoc]
    exact (X * S).smul_mem c (hx s hs)

def Closed (S X : Submodule K L) : Prop := sat S X ≤ X

theorem productMono {X Y U V : Submodule K L} (hx : X ≤ U) (hy : Y ≤ V) :
    X * Y ≤ U * V :=
  Submodule.mul_le.mpr fun _ a _ b => Submodule.mul_mem_mul (hx a) (hy b)

theorem selfLe {S : Submodule K L} (hS : (1 : L) ∈ S) (X : Submodule K L) : X ≤ X * S := by
  intro x hx
  rw [← mul_one x]
  exact Submodule.mul_mem_mul hx hS

theorem memShift {x y : L} {X : Submodule K L} :
    y ∈ shift x X ↔ ∃ z ∈ X, x * z = y :=
  Submodule.mem_span_singleton_mul

theorem shiftMul (x : L) (X S : Submodule K L) : shift x (X * S) = shift x X * S :=
  (mul_assoc _ _ _).symm

theorem shiftDim {x : L} (hx : x ≠ 0) (X : Submodule K L) :
    finrank K (shift x X) = finrank K X := by
  let e := (Units.mk0 x hx).mulLeftLinearEquiv K L
  have he : shift x X = X.map e.toLinearMap := by
    ext z
    exact memShift
  rw [he, LinearEquiv.finrank_map_eq]

theorem shiftFinite (x : L) (X : Submodule K L) [Module.Finite K X] : Module.Finite K (shift x X) :=
  finiteProduct _ _

theorem shiftInv {x : L} (hx : x ≠ 0) (X : Submodule K L) : shift x⁻¹ (shift x X) = X := by
  ext z
  constructor
  · intro hz
    obtain ⟨y, hy, rfl⟩ := memShift.mp hz
    obtain ⟨w, hw, rfl⟩ := memShift.mp hy
    rw [inv_mul_cancel_left₀ hx]
    exact hw
  · intro hz
    exact memShift.mpr ⟨x * z, memShift.mpr ⟨z, hz, rfl⟩, inv_mul_cancel_left₀ hx z⟩

theorem shiftInc {x : L} (hx : x ≠ 0) (S X : Submodule K L) :
    inc S (shift x X) = inc S X := by
  rw [inc, ← shiftMul, shiftDim hx, shiftDim hx, inc]

theorem memSat {S X : Submodule K L} {x : L} :
    x ∈ sat S X ↔ ∀ s ∈ S, x * s ∈ X * S := Iff.rfl

theorem leSat (S X : Submodule K L) : X ≤ sat S X :=
  fun _ hx => memSat.mpr fun _ hs => Submodule.mul_mem_mul hx hs

theorem satMul (S X : Submodule K L) : sat S X * S = X * S :=
  le_antisymm (Submodule.mul_le.mpr fun _ hx => memSat.mp hx)
    (productMono (leSat S X) le_rfl)

theorem satMono {S X Y : Submodule K L} (h : X ≤ Y) : sat S X ≤ sat S Y :=
  fun _ hx => memSat.mpr fun s hs => productMono h le_rfl (memSat.mp hx s hs)

theorem satClosed (S X : Submodule K L) : Closed S (sat S X) := by
  intro x hx
  rw [memSat, satMul] at hx
  exact memSat.mpr hx

theorem closedInf {S X Y : Submodule K L} (hx : Closed S X) (hy : Closed S Y) :
    Closed S (X ⊓ Y) :=
  le_inf ((satMono inf_le_left).trans hx) ((satMono inf_le_right).trans hy)

theorem closedShift {S X : Submodule K L} {x : L} (hx : x ≠ 0) (h : Closed S X) :
    Closed S (shift x X) := by
  intro y hy
  refine memShift.mpr ⟨x⁻¹ * y, h (memSat.mpr ?_), mul_inv_cancel_left₀ hx y⟩
  intro s hs
  have he := memSat.mp hy s hs
  rw [← shiftMul] at he
  obtain ⟨z, hz, he⟩ := memShift.mp he
  rw [mul_assoc, ← he, inv_mul_cancel_left₀ hx]
  exact hz

theorem closedCut {S X : Submodule K L} (h : Closed S X) (f : L →ₗ[K] K) (Y : Submodule K L) :
    Closed S (cut f S X Y) := by
  intro x hx
  refine ⟨h (satMono inf_le_left hx), memAnn.mpr ?_⟩
  intro z hz
  refine Submodule.mul_induction_on (C := fun t => f (x * t) = 0) hz ?_ ?_
  · intro y hy s hs
    have he := (cutProduct f S X Y (memSat.mp hx s hs)).2
    rw [mul_comm y s, ← mul_assoc]
    exact memAnn.mp he y hy
  · intro a b ha hb
    rw [mul_add, map_add, ha, hb, add_zero]

theorem satFinite {S X : Submodule K L} [Module.Finite K S] [Module.Finite K X]
    (hS : (1 : L) ∈ S) : Module.Finite K (sat S X) := by
  have := finiteProduct X S
  apply Submodule.finiteDimensional_of_le (S₂ := X * S)
  rw [← satMul]
  exact selfLe hS _

theorem satInc {S X : Submodule K L} [Module.Finite K S] [Module.Finite K X]
    (hS : (1 : L) ∈ S) : inc S (sat S X) ≤ inc S X := by
  have := satFinite (X := X) hS
  rw [inc, satMul, inc]
  have he := Submodule.finrank_mono (leSat S X)
  omega

theorem sumBound {S X Y : Submodule K L} [Module.Finite K S] [Module.Finite K X]
    [Module.Finite K Y] (hS : (1 : L) ∈ S) :
    inc S (sat S (X ⊔ Y)) + inc S (X ⊓ Y) ≤ inc S X + inc S Y := by
  have := finiteProduct X S
  have := finiteProduct Y S
  have := finiteProduct (X ⊓ Y) S
  have := finiteProduct (X ⊔ Y) S
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq X Y
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq (X * S) (Y * S)
  have h₃ := Submodule.finrank_mono (show (X ⊓ Y) * S ≤ (X * S) ⊓ (Y * S) from
    le_inf (productMono inf_le_left le_rfl) (productMono inf_le_right le_rfl))
  have h₄ := Submodule.finrank_mono (selfLe hS (X ⊓ Y))
  have h₅ := Submodule.finrank_mono (selfLe hS (X ⊔ Y))
  rw [Submodule.sup_mul] at h₅
  apply le_trans (Nat.add_le_add_right (satInc hS) _)
  unfold inc
  rw [Submodule.sup_mul]
  omega

theorem sumSmall {S X Y : Submodule K L} [Module.Finite K S] [Module.Finite K X]
    [Module.Finite K Y] (h : inc S X < finrank K S)
    (hi : X ⊓ Y ≠ ⊥) :
    finrank K ((X ⊔ Y) * S) < finrank K (Y * S) + finrank K X := by
  have := finiteProduct X S
  have := finiteProduct Y S
  obtain ⟨x, hx, hn⟩ := (Submodule.ne_bot_iff _).mp hi
  have he : shift x S ≤ (X * S) ⊓ (Y * S) := by
    intro z hz
    obtain ⟨s, hs, rfl⟩ := memShift.mp hz
    exact ⟨Submodule.mul_mem_mul hx.1 hs, Submodule.mul_mem_mul hx.2 hs⟩
  have h₁ := Submodule.finrank_mono he
  rw [shiftDim hn] at h₁
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq (X * S) (Y * S)
  rw [Submodule.sup_mul]
  unfold inc at h
  omega

theorem separate {S X : Submodule K L} (hc : Closed S X) {z : L} (hz : z ∉ X) :
    ∃ f : L →ₗ[K] K, (∀ a ∈ X * S, f a = 0) ∧ z ∉ ann f S := by
  have he : ¬ ∀ s ∈ S, z * s ∈ X * S := fun h => hz (hc (memSat.mpr h))
  push Not at he
  obtain ⟨s, hs, h⟩ := he
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  refine ⟨f, ?_, fun ha => hf (memAnn.mp ha s hs)⟩
  intro a ha
  have he : f a ∈ (X * S).map f := Submodule.mem_map.mpr ⟨a, ha, rfl⟩
  rw [hmap] at he
  exact (Submodule.mem_bot K).mp he

-- Fields, stable spaces and minimal cells.

def ambient (S : Submodule K L) : Submodule K L :=
  (IntermediateField.adjoin K (S : Set L)).toSubmodule

def FieldSpace (F : Submodule K L) : Prop :=
  (1 : L) ∈ F ∧ F * F ≤ F

def asField (F : Submodule K L) [Module.Finite K F] (h : FieldSpace F) : IntermediateField K L where
  carrier := F
  zero_mem' := F.zero_mem
  add_mem' := F.add_mem
  one_mem' := h.1
  mul_mem' hx hy := h.2 (Submodule.mul_mem_mul hx hy)
  algebraMap_mem' c := by
    have he := F.smul_mem c h.1
    rw [Algebra.smul_def, mul_one] at he
    exact he
  inv_mem' x hx := by
    by_cases hn : x = 0
    · rw [hn, inv_zero]
      exact F.zero_mem
    have he : shift x F ≤ F := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := memShift.mp hy
      exact h.2 (Submodule.mul_mem_mul hx hz)
    have eq := Submodule.eq_of_le_of_finrank_eq he (shiftDim hn F)
    obtain ⟨z, hz, heq⟩ := memShift.mp (eq.symm ▸ h.1 : (1 : L) ∈ shift x F)
    rw [← mul_one x⁻¹, ← heq, inv_mul_cancel_left₀ hn]
    exact hz

def lifted (M : IntermediateField K L) (X : Submodule K L)
    (h : M.toSubmodule * X ≤ X) : Submodule M L where
  carrier := X
  zero_mem' := X.zero_mem
  add_mem' := X.add_mem
  smul_mem' c _ hx := h (Submodule.mul_mem_mul c.property hx)

def stabilizer (X : Submodule K L) : Submodule K L where
  carrier := {a | ∀ x ∈ X, a * x ∈ X}
  zero_mem' := by simp
  add_mem' ha hb x hx := by
    rw [add_mul]
    exact X.add_mem (ha x hx) (hb x hx)
  smul_mem' c a ha x hx := by
    rw [smul_mul_assoc]
    exact X.smul_mem c (ha x hx)

structure Cell (S X : Submodule K L) : Prop where
  finite : Module.Finite K X
  nonzero : X ≠ ⊥
  inside : X ≤ ambient S
  proper : X ≠ ambient S
  closed : Closed S X
  small : inc S X + 1 < finrank K S

structure Kernel (S F : Submodule K L) : Prop where
  cell : Cell S F
  one : (1 : L) ∈ F
  least : ∀ {X : Submodule K L}, Cell S X → inc S X = inc S F → finrank K F ≤ finrank K X

theorem stabMem {a : L} {X : Submodule K L} :
    a ∈ stabilizer X ↔ ∀ x ∈ X, a * x ∈ X := Iff.rfl

theorem stabField (X : Submodule K L) : FieldSpace (stabilizer X) := by
  refine ⟨stabMem.mpr (fun x hx => by rw [one_mul]; exact hx), Submodule.mul_le.mpr ?_⟩
  intro a ha b hb
  exact stabMem.mpr fun x hx => by
    rw [mul_assoc]
    exact stabMem.mp ha _ (stabMem.mp hb x hx)

theorem stabFinite {X : Submodule K L} [Module.Finite K X] (h : X ≠ ⊥) :
    Module.Finite K (stabilizer X) := by
  obtain ⟨x, hx, hn⟩ := (Submodule.ne_bot_iff _).mp h
  let g : stabilizer X →ₗ[K] X :=
    ((Algebra.lmul K L x).comp (stabilizer X).subtype).codRestrict X fun a => by
      change x * (a : L) ∈ X
      rw [mul_comm]
      exact stabMem.mp a.property x hx
  apply Module.Finite.of_injective g
  intro a b hab
  exact Subtype.ext (mul_left_cancel₀ hn (congrArg Subtype.val hab))

theorem stableDim {F X : Submodule K L} [Module.Finite K F] (hf : FieldSpace F)
    (hx : F * X ≤ X) : finrank K F ∣ finrank K X := by
  let M := asField F hf
  let V := lifted M X hx
  exact Module.finrank_dvd_finrank_right K M V

theorem gap {F X Y : Submodule K L} [Module.Finite K F] [Module.Finite K Y]
    (hf : FieldSpace F) (hx : F * X ≤ X) (hy : F * Y ≤ Y) (h : X < Y) :
    finrank K X + finrank K F ≤ finrank K Y := by
  have hlt := Submodule.finrank_lt_finrank_of_lt h
  have hd := Nat.dvd_sub (stableDim hf hy) (stableDim hf hx)
  have hp := Nat.le_of_dvd (show 0 < finrank K Y - finrank K X by omega) hd
  omega

theorem cellPositive {S X : Submodule K L} [Module.Finite K S] (hS : (1 : L) ∈ S) (hc : Cell S X) :
    0 < inc S X := by
  have := hc.finite
  by_contra hn
  have he : X = X * S := by
    have hle := selfLe hS X
    have := finiteProduct X S
    apply Submodule.eq_of_le_of_finrank_le hle
    unfold inc at hn
    omega
  have := stabFinite hc.nonzero
  let M := asField (stabilizer X) (stabField X)
  have hs : IntermediateField.adjoin K (S : Set L) ≤ M := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro s hs
    exact stabMem.mpr fun x hx => by
      rw [mul_comm, he]
      exact Submodule.mul_mem_mul hx hs
  obtain ⟨x, hx, hnx⟩ := (Submodule.ne_bot_iff _).mp hc.nonzero
  have hx' : x ∈ IntermediateField.adjoin K (S : Set L) := hc.inside hx
  apply hc.proper
  apply le_antisymm hc.inside
  intro y hy
  have ha := hs ((IntermediateField.adjoin K (S : Set L)).mul_mem (show y ∈ IntermediateField.adjoin K (S : Set L) from hy) ((IntermediateField.adjoin K (S : Set L)).inv_mem hx'))
  have hz := stabMem.mp ha x hx
  rwa [inv_mul_cancel_right₀ hnx] at hz

theorem cellShift {S X : Submodule K L} (hc : Cell S X) {x : L}
    (hx : x ∈ ambient S) (hn : x ≠ 0) : Cell S (shift x X) := by
  have := hc.finite
  have hx' : x ∈ IntermediateField.adjoin K (S : Set L) := hx
  refine ⟨shiftFinite _ _, ?_, ?_, ?_, closedShift hn hc.closed, ?_⟩
  · obtain ⟨z, hz, hzn⟩ := (Submodule.ne_bot_iff _).mp hc.nonzero
    exact (Submodule.ne_bot_iff _).mpr ⟨x * z, memShift.mpr ⟨z, hz, rfl⟩, mul_ne_zero hn hzn⟩
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := memShift.mp hy
    exact (IntermediateField.adjoin K (S : Set L)).mul_mem hx' (show z ∈ IntermediateField.adjoin K (S : Set L) from hc.inside hz)
  · intro he
    apply hc.proper
    apply le_antisymm hc.inside
    intro y hy
    have hz : x * y ∈ shift x X := by
      rw [he]
      exact (IntermediateField.adjoin K (S : Set L)).mul_mem hx' (show y ∈ IntermediateField.adjoin K (S : Set L) from hy)
    obtain ⟨z, hz, heq⟩ := memShift.mp hz
    rw [← mul_left_cancel₀ hn heq]
    exact hz
  · rw [shiftInc hn]
    exact hc.small

theorem chooseKernel {S X : Submodule K L} (hc : Cell S X) :
    ∃ F : Submodule K L, Kernel S F ∧ inc S F = inc S X := by
  classical
  let P (n : ℕ) := ∃ Y : Submodule K L, Cell S Y ∧ inc S Y = inc S X ∧ finrank K Y = n
  have hex : ∃ n, P n := ⟨_, X, hc, rfl, rfl⟩
  obtain ⟨Y, hy, he, hn⟩ := Nat.find_spec hex
  obtain ⟨y, hyy, hy0⟩ := (Submodule.ne_bot_iff _).mp hy.nonzero
  have hy' : y ∈ IntermediateField.adjoin K (S : Set L) := hy.inside hyy
  have h := cellShift hy (show y⁻¹ ∈ ambient S from (IntermediateField.adjoin K (S : Set L)).inv_mem hy') (inv_ne_zero hy0)
  have he' : inc S (shift y⁻¹ Y) = inc S X := (shiftInc (inv_ne_zero hy0) S Y).trans he
  refine ⟨shift y⁻¹ Y, ⟨h, memShift.mpr ⟨y, hyy, inv_mul_cancel₀ hy0⟩, ?_⟩, he'⟩
  intro Z hz hz'
  rw [shiftDim (inv_ne_zero hy0), hn]
  exact Nat.find_min' hex ⟨Z, hz, hz'.trans he', rfl⟩

theorem noStable {S F X : Submodule K L} [Module.Finite K S] (hS : (1 : L) ∈ S)
    (hk : Kernel S F) (hf : FieldSpace F) (hc : Cell S X) (h : inc S F < inc S X) :
    ¬ F * X ≤ X := by
  have := hk.cell.finite
  have := hc.finite
  have := finiteProduct F S
  have := finiteProduct X S
  intro he
  have hd : finrank K F ∣ inc S X := by
    apply Nat.dvd_sub _ (stableDim hf he)
    apply stableDim hf
    rw [← mul_assoc]
    exact productMono he le_rfl
  have hd' : finrank K F ∣ inc S F := by
    apply Nat.dvd_sub _ (stableDim hf hf.2)
    apply stableDim hf
    rw [← mul_assoc]
    exact productMono hf.2 le_rfl
  have hl : S ≤ F * S := by
    intro s hs
    rw [← one_mul s]
    exact Submodule.mul_mem_mul hk.one hs
  have hgap := Nat.le_of_dvd (show 0 < inc S X - inc S F by omega) (Nat.dvd_sub hd hd')
  have hdim := Submodule.finrank_mono hl
  have hsmall := hc.small
  have hle := Submodule.finrank_mono (selfLe hS F)
  unfold inc at *
  omega

theorem productGap {S F X : Submodule K L} [Module.Finite K S]
    (hk : Kernel S F) (hf : FieldSpace F) (h : F < X)
    [Module.Finite K X] (hs : F * X ≤ X) :
    finrank K (F * S) + finrank K F ≤ finrank K (X * S) := by
  have := hk.cell.finite
  have := finiteProduct X S
  have hlt : F * S < X * S := by
    refine lt_of_le_of_ne (productMono h.le le_rfl) ?_
    intro he
    apply h.ne
    apply le_antisymm h.le
    intro x hx
    apply hk.cell.closed
    rw [memSat, he]
    exact fun s hs => Submodule.mul_mem_mul hx hs
  apply gap hf _ _ hlt
  · rw [← mul_assoc]
    exact productMono hf.2 le_rfl
  · rw [← mul_assoc]
    exact productMono hs le_rfl

-- The induction will use all kernels below the current boundary.

def Established (S F : Submodule K L) : Prop :=
  FieldSpace F ∧
  (∀ X, Cell S X → inc S X = inc S F → F * X ≤ X) ∧
  (∀ G, Kernel S G → inc S G < inc S F → F ≤ G)

def Prior (S F : Submodule K L) : Prop :=
  ∀ G, Kernel S G → inc S G < inc S F → Established S G

theorem lowerMax {S F : Submodule K L} (h : ∃ G, Kernel S G ∧ inc S G < inc S F) :
    ∃ P, Kernel S P ∧ inc S P < inc S F ∧
      ∀ G, Kernel S G → inc S G < inc S F → inc S G ≤ inc S P := by
  classical
  let Q (n : ℕ) := ∃ G, Kernel S G ∧ inc S G = n
  obtain ⟨G, hg, hl⟩ := h
  have he : Q (inc S G) := ⟨G, hg, rfl⟩
  obtain ⟨P, hp, eq⟩ := Nat.findGreatest_spec (P := Q)
    (show inc S G ≤ inc S F - 1 by omega) he
  have hh := Nat.findGreatest_le (P := Q) (inc S F - 1)
  refine ⟨P, hp, by omega, ?_⟩
  intro U hu hu'
  rw [eq]
  exact Nat.le_findGreatest (P := Q) (show inc S U ≤ inc S F - 1 by omega) ⟨U, hu, rfl⟩

theorem lowerMin {S F G : Submodule K L} (h : ∃ H, Kernel S H ∧ inc S G < inc S H ∧
    inc S H ≤ inc S F) :
    ∃ H, Kernel S H ∧ inc S G < inc S H ∧ inc S H ≤ inc S F ∧
      ∀ U, Kernel S U → inc S G < inc S U → inc S H ≤ inc S U := by
  classical
  let Q (n : ℕ) := ∃ H, Kernel S H ∧ inc S G < inc S H ∧ inc S H = n
  obtain ⟨H, hh, hl, hu⟩ := h
  have he : ∃ n, Q n := ⟨_, H, hh, hl, rfl⟩
  obtain ⟨J, hj, hj', eq⟩ := Nat.find_spec he
  have hm (U) (hU : Kernel S U) (hU' : inc S G < inc S U) : inc S J ≤ inc S U := by
    rw [eq]
    exact Nat.find_min' he ⟨U, hU, hU', rfl⟩
  exact ⟨J, hj, hj', (hm H hh hl).trans hu, hm⟩

theorem normalizedBad {X P : Submodule K L} (h : ¬ P * X ≤ X) :
    ∃ x : L, x ∈ X ∧ x ≠ 0 ∧ (1 : L) ∈ shift x⁻¹ X ∧ ¬ P ≤ shift x⁻¹ X := by
  rw [Submodule.mul_le] at h
  push Not at h
  obtain ⟨p, hp, x, hx, hn⟩ := h
  have h0 : x ≠ 0 := by
    intro he
    rw [he, mul_zero] at hn
    exact hn X.zero_mem
  refine ⟨x, hx, h0, memShift.mpr ⟨x, hx, inv_mul_cancel₀ h0⟩, ?_⟩
  intro he
  obtain ⟨z, hz, rfl⟩ := memShift.mp (he hp)
  rw [mul_comm, mul_inv_cancel_left₀ h0] at hn
  exact hn hz

theorem smallCell {S G X : Submodule K L} (hg : Kernel S G)
    (h : X ≤ G) (hn : X ≠ ⊥) (hc : Closed S X) (hb : inc S X ≤ inc S G) : Cell S X := by
  have := hg.cell.finite
  refine ⟨Submodule.finiteDimensional_of_le h, hn, h.trans hg.cell.inside, ?_, hc, ?_⟩
  · intro he
    exact hg.cell.proper (le_antisymm hg.cell.inside (he ▸ h))
  · exact lt_of_le_of_lt (Nat.add_le_add_right hb _) hg.cell.small

theorem lowerRank {S F G : Submodule K L} (hp : Prior S F)
    (hg : Kernel S G) (h : inc S G < inc S F)
    {X : Submodule K L} (hc : Cell S X) (he : inc S X ≤ inc S G) : finrank K G ≤ finrank K X := by
  rcases he.eq_or_lt with he | he
  · exact hg.least hc he
  obtain ⟨U, hu, eq⟩ := chooseKernel hc
  have := hu.cell.finite
  have hu' : inc S U < inc S G := eq.trans_lt he
  exact (Submodule.finrank_mono ((hp G hg h).2.2 U hu hu')).trans (hu.least hc eq.symm)

theorem belowBound {S F G : Submodule K L} (hp : Prior S F)
    (hg : Kernel S G) (h : inc S G < inc S F)
    {X : Submodule K L} (hc : Cell S X) (he : X < G) : inc S G < inc S X := by
  have := hg.cell.finite
  exact lt_of_not_ge fun hb => (Submodule.finrank_lt_finrank_of_lt he).not_ge
    (lowerRank hp hg h hc hb)

theorem missedBound {S F P X : Submodule K L} (hp : Prior S F)
    (hP : Kernel S P) (hl : inc S P < inc S F)
    (hm : ∀ G, Kernel S G → inc S G < inc S F → inc S G ≤ inc S P)
    (hc : Cell S X) (hx : (1 : L) ∈ X) (hn : ¬ P ≤ X) : inc S F ≤ inc S X := by
  apply le_of_not_gt
  intro h
  obtain ⟨G, hg, eq⟩ := chooseKernel hc
  have hg' := eq.trans_lt h
  have he : P ≤ G := by
    rcases (hm G hg hg').eq_or_lt with he | he
    · have hle : P ≤ G := by
        intro x hx
        rw [← mul_one x]
        exact (hp P hP hl).2.1 G hg.cell he (Submodule.mul_mem_mul hx hg.one)
      exact hle
    · exact (hp P hP hl).2.2 G hg he
  apply hn
  intro x hx'
  rw [← mul_one x]
  exact (hp G hg hg').2.1 X hc eq.symm (Submodule.mul_mem_mul (he hx') hx)

theorem crossCut {S X Y P : Submodule K L} [Module.Finite K S] (hS : (1 : L) ∈ S)
    (hc : Cell S X) (hd : Cell S Y) (hx : (1 : L) ∈ X) (hy : (1 : L) ∈ Y)
    (hp : P ≤ Y) (hn : ¬ P ≤ X) (hr : finrank K Y ≤ finrank K X) :
    ∃ Z W, Z ≤ Y ∧ (1 : L) ∈ Z ∧ ¬ P ≤ Z ∧ W < X ∧ W ≠ ⊥ ∧
      Closed S Z ∧ Closed S W ∧ inc S Z + inc S W ≤ inc S X + inc S Y := by
  have := hc.finite
  have := hd.finite
  have := finiteProduct Y S
  rw [SetLike.le_def] at hn
  push Not at hn
  obtain ⟨z, hz, hz'⟩ := hn
  obtain ⟨f, hf, hn⟩ := separate hc.closed hz'
  refine ⟨cut f S Y X, cut f S X Y, inf_le_left, ⟨hy, memAnn.mpr ?_⟩, ?_, ?_,
    cutNonzero f S X Y hy hf hr ?_, closedCut hd.closed f X, closedCut hc.closed f Y, ?_⟩
  · intro a ha
    rw [one_mul]
    exact hf a ha
  · intro he
    apply hn
    apply memAnn.mpr
    intro s hs
    have hh := memAnn.mp (he hz).2 _ (Submodule.mul_mem_mul hx hs)
    rwa [one_mul] at hh
  · apply lt_of_le_not_ge inf_le_left
    intro he
    apply hn
    apply memAnn.mpr
    intro s hs
    have hh := memAnn.mp (he hx).2 _ (Submodule.mul_mem_mul (hp hz) hs)
    rwa [one_mul] at hh
  · have hh := hd.small
    unfold inc at hh
    omega
  · rw [add_comm (inc S X) (inc S Y)]
    exact cutBound f S Y X hS

theorem sumBelow {S G X H : Submodule K L} [Module.Finite K S] (hS : (1 : L) ∈ S)
    (hg : Kernel S G) (fg : FieldSpace G) (hc : Cell S X) (hx : (1 : L) ∈ X)
    (hr : finrank K X ≤ finrank K G) (h : G < H) (hs : G * H ≤ H)
    (hu : sat S (X ⊔ G) ≤ H) : sat S (X ⊔ G) < H := by
  have := hg.cell.finite
  have := hc.finite
  apply lt_of_le_of_ne hu
  intro he
  have hfin : Module.Finite K H := by rw [← he]; exact satFinite hS
  have hgap := productGap hg fg h hs
  have hi : X ⊓ G ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨1, ⟨hx, hg.one⟩, one_ne_zero⟩
  have hsm := sumSmall (show inc S X < finrank K S from by have := hc.small; omega) hi
  rw [← satMul S (X ⊔ G), he] at hsm
  omega

theorem sumBoundary {S F G X : Submodule K L} [Module.Finite K S] (hS : (1 : L) ∈ S)
    (hp : Prior S F) (hg : Kernel S G) (hl : inc S G < inc S F)
    (hc : Cell S X) (hx : (1 : L) ∈ X) (hr : finrank K X ≤ finrank K G)
    (hprev : ∀ H, Kernel S H → inc S H < inc S G → X ≤ H) :
    inc S G ≤ inc S (sat S (X ⊔ G)) := by
  have := hg.cell.finite
  have := hc.finite
  have fg := (hp G hg hl).1
  let U := sat S (X ⊔ G)
  have hgu : G ≤ U := le_sup_right.trans (leSat S _)
  have hu : U ≤ ambient S := by
    intro x h
    have he := memSat.mp h 1 hS
    rw [mul_one] at he
    have hle : (X ⊔ G) * S ≤ ambient S := by
      apply Submodule.mul_le.mpr
      intro x hx s hs
      exact (IntermediateField.adjoin K (S : Set L)).mul_mem (show x ∈ IntermediateField.adjoin K (S : Set L) from
        sup_le hc.inside hg.cell.inside hx) (IntermediateField.subset_adjoin K _ hs)
    exact hle he
  have hn : U ≠ ⊥ := fun he => hg.cell.nonzero (le_bot_iff.mp (he ▸ hgu))
  apply le_of_not_gt
  intro hb
  have hsmall := lt_trans (Nat.add_lt_add_right hb 1) hg.cell.small
  by_cases he : ∃ H, Kernel S H ∧ inc S H < inc S G
  · obtain ⟨H, hh, hh', hm⟩ := lowerMax he
    have hgh := (hp G hg hl).2.2 H hh hh'
    have hlt : G < H := lt_of_le_of_ne hgh (fun h => hh'.ne (congrArg (inc S) h.symm))
    have hsub : U ≤ H :=
      (satMono (sup_le (hprev H hh hh') hgh)).trans hh.cell.closed
    have hst : G * H ≤ H := (productMono hgh le_rfl).trans (hp H hh (hh'.trans hl)).1.2
    have hstrict := sumBelow hS hg fg hc hx hr hlt hst hsub
    have hcell : Cell S U := ⟨satFinite hS, hn, hu,
      fun h => hh.cell.proper (le_antisymm hh.cell.inside (h ▸ hsub)), satClosed S _, hsmall⟩
    exact (belowBound hp hh (hh'.trans hl) hcell hstrict).not_ge (by
      obtain ⟨J, hj, eq⟩ := chooseKernel hcell
      exact eq.symm.trans_le (hm J hj (eq.trans_lt hb)))
  · have hlt : G < ambient S := lt_of_le_of_ne hg.cell.inside hg.cell.proper
    have hst : G * ambient S ≤ ambient S := by
      apply Submodule.mul_le.mpr
      intro x hx y hy
      exact (IntermediateField.adjoin K (S : Set L)).mul_mem (show x ∈ IntermediateField.adjoin K (S : Set L) from hg.cell.inside hx) (show y ∈ IntermediateField.adjoin K (S : Set L) from hy)
    have hstrict := sumBelow hS hg fg hc hx hr hlt hst hu
    obtain ⟨J, hj, eq⟩ := chooseKernel
      (show Cell S U from ⟨satFinite hS, hn, hu, hstrict.ne, satClosed S _, hsmall⟩)
    exact he ⟨J, hj, eq.trans_lt hb⟩

theorem lowerContainment {S F : Submodule K L} [Module.Finite K S] (hS : (1 : L) ∈ S)
    (hf : Kernel S F) (hp : Prior S F) :
    ∀ G, Kernel S G → inc S G < inc S F → F ≤ G := by
  intro G hg hl
  obtain ⟨P, hP, hP', hm⟩ := lowerMax ⟨G, hg, hl⟩
  obtain ⟨x, hx, hn, hx1, hbad⟩ := normalizedBad (noStable hS hP (hp P hP hP').1 hf.cell hP')
  let X := shift x⁻¹ F
  have hx' : x ∈ IntermediateField.adjoin K (S : Set L) := hf.cell.inside hx
  have hc : Cell S X := cellShift hf.cell (show x⁻¹ ∈ ambient S from (IntermediateField.adjoin K (S : Set L)).inv_mem hx') (inv_ne_zero hn)
  have he : inc S X = inc S F := shiftInc (inv_ne_zero hn) S F
  have hdim : finrank K X = finrank K F := shiftDim (inv_ne_zero hn) F
  have hX : ∀ U, Kernel S U → inc S U < inc S F → X ≤ U := by
    intro U hu hu'
    generalize eq : inc S U = n
    induction n using Nat.strong_induction_on generalizing U with
    | h n ih =>
      have := hu.cell.finite
      have := hc.finite
      have hprev : ∀ H, Kernel S H → inc S H < inc S U → X ≤ H :=
        fun H hh hh' => ih (inc S H) (hh'.trans_eq eq) H hh (hh'.trans hu') rfl
      have hpu : P ≤ U := by
        rcases (hm U hu hu').eq_or_lt with he' | he'
        · intro a ha
          rw [← mul_one a]
          exact (hp P hP hP').2.1 U hu.cell he' (Submodule.mul_mem_mul ha hu.one)
        · exact (hp P hP hP').2.2 U hu he'
      by_cases hr : finrank K U ≤ finrank K X
      · obtain ⟨Z, W, hz, hz1, hzn, hw, hwn, hzc, hwc, hb⟩ :=
          crossCut hS hc hu.cell hx1 hu.one hpu hbad hr
        have hw' : inc S U ≤ inc S W := by
          by_contra hnot
          have hsmall : inc S W + 1 < finrank K S := by
            have := hu.cell.small
            omega
          have hcw : Cell S W := ⟨Submodule.finiteDimensional_of_le hw.le, hwn,
            hw.le.trans hc.inside, fun h => hc.proper (le_antisymm hc.inside (h ▸ hw.le)),
            hwc, hsmall⟩
          obtain ⟨J, hj, ej⟩ := chooseKernel hcw
          have hlt : inc S J < inc S U := by omega
          have hsub : W < J := lt_of_le_not_ge (hw.le.trans (hprev J hj hlt))
            (fun h => hw.not_ge ((hprev J hj hlt).trans h))
          exact (belowBound hp hj (hlt.trans hu') hcw hsub).ne ej
        have hcz : Cell S Z := ⟨Submodule.finiteDimensional_of_le hz,
          (Submodule.ne_bot_iff _).mpr ⟨1, hz1, one_ne_zero⟩, hz.trans hu.cell.inside,
          fun h => hu.cell.proper (le_antisymm hu.cell.inside (h ▸ hz)),
          hzc, by have := hf.cell.small; omega⟩
        have hz' := missedBound hp hP hP' hm hcz hz1 hzn
        have hmin := hf.least hcz (by omega)
        have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge hz
          (fun h => hzn (hpu.trans h)))
        omega
      · have hs := sumBoundary hS hp hu hu' hc hx1 (by omega) hprev
        have hb := sumBound (X := X) (Y := U) hS
        have hi : X ⊓ U ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨1, ⟨hx1, hu.one⟩, one_ne_zero⟩
        have hci : Cell S (X ⊓ U) := ⟨inferInstance, hi, inf_le_left.trans hc.inside,
          fun h => hc.proper (le_antisymm hc.inside (h ▸ inf_le_left)),
          closedInf hc.closed hu.cell.closed, by have := hc.small; omega⟩
        have hlow := missedBound hp hP hP' hm hci ⟨hx1, hu.one⟩
          (fun h => hbad (h.trans inf_le_left))
        have hd := hf.least hci (by omega)
        exact (Submodule.eq_of_le_of_finrank_le (inf_le_left : X ⊓ U ≤ X)
          (by omega)).symm.le.trans inf_le_right
  have hle := hX G hg hl
  have hxinv : x⁻¹ ∈ G := hle (memShift.mpr ⟨1, hf.one, mul_one _⟩)
  have := hg.cell.finite
  have hxg : x ∈ G := by
    have hh : (x⁻¹)⁻¹ ∈ G := (asField G (hp G hg hl).1).inv_mem' _ hxinv
    rwa [inv_inv] at hh
  intro z hz
  have hh := (hp G hg hl).1.2 (Submodule.mul_mem_mul hxg
    (hle (memShift.mpr ⟨z, hz, rfl⟩)))
  rwa [mul_inv_cancel_left₀ hn] at hh

theorem ambientProduct {S : Submodule K L} (hS : (1 : L) ∈ S) :
    ambient S * S = ambient S := by
  refine le_antisymm (Submodule.mul_le.mpr ?_) (selfLe hS _)
  intro x hx s hs
  exact (IntermediateField.adjoin K (S : Set L)).mul_mem (show x ∈ IntermediateField.adjoin K (S : Set L) from hx)
    (IntermediateField.subset_adjoin K _ hs)

theorem ambientDual {S X : Submodule K L} [Module.Finite K S] [Module.Finite K (ambient S)]
    (hS : (1 : L) ∈ S) (hc : Cell S X) :
    ∃ V, Cell S V ∧ inc S V ≤ inc S X ∧ finrank K V + finrank K (X * S) = finrank K (ambient S) := by
  have := hc.finite
  have := finiteProduct X S
  let E := ambient S
  have he : X * S ≤ E := by
    rw [show E = ambient S from rfl, ← ambientProduct hS]
    exact productMono hc.inside le_rfl
  have hlt : X * S < E := by
    apply lt_of_le_of_ne he
    intro eq
    apply hc.proper
    apply le_antisymm hc.inside
    intro a ha
    apply hc.closed
    rw [memSat, eq]
    exact fun s hs => (IntermediateField.adjoin K (S : Set L)).mul_mem (show a ∈ IntermediateField.adjoin K (S : Set L) from ha)
      (IntermediateField.subset_adjoin K _ hs)
  obtain ⟨a, ha, hn⟩ := SetLike.not_le_iff_exists.mp hlt.not_ge
  obtain ⟨f, hf, hm⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  have hz : ∀ z ∈ X * S, f z = 0 := by
    intro z hz
    have h : f z ∈ (X * S).map f := Submodule.mem_map.mpr ⟨z, hz, rfl⟩
    rw [hm] at h
    exact (Submodule.mem_bot K).mp h
  let V := cut f S E X
  have hV : (1 : L) ∈ V :=
    ⟨one_mem (IntermediateField.adjoin K (S : Set L)), memAnn.mpr fun z hy => by
      rw [one_mul]
      exact hz z hy⟩
  have hb := cutBound f S E X hS
  have hinc : inc S V ≤ inc S X := by
    have hz : inc S E = 0 := by rw [inc, ambientProduct hS, Nat.sub_self]
    unfold V
    omega
  have hn' : (X * S) ⊓ ann f E = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    apply (Submodule.mem_bot K).mpr
    by_contra h0
    have hx' : x ∈ IntermediateField.adjoin K (S : Set L) := he hx.1
    have hy : x⁻¹ * a ∈ E := (IntermediateField.adjoin K (S : Set L)).mul_mem ((IntermediateField.adjoin K (S : Set L)).inv_mem hx') (show a ∈ IntermediateField.adjoin K (S : Set L) from ha)
    have hh := memAnn.mp hx.2 _ hy
    rw [mul_inv_cancel_left₀ h0] at hh
    exact hf hh
  have h₁ := pairDim f (X * S) E
  have h₂ := pairDim f E (X * S)
  rw [hn', finrank_bot, pairRank f (X * S) E] at h₁
  have hdim : finrank K V + finrank K (X * S) = finrank K E := by
    unfold V cut
    omega
  have hpos := Submodule.finrank_lt_finrank_of_lt
    (show (⊥ : Submodule K L) < X * S from
      bot_lt_iff_ne_bot.mpr (fun he => hc.nonzero (le_bot_iff.mp (he ▸ selfLe hS X))))
  rw [finrank_bot] at hpos
  have hclosed : Closed S E := by
    intro x hx
    have h := memSat.mp hx 1 hS
    rw [mul_one, ambientProduct hS] at h
    exact h
  have hfin : Module.Finite K V := Submodule.finiteDimensional_of_le (show V ≤ ambient S from inf_le_left)
  refine ⟨V, ⟨hfin, (Submodule.ne_bot_iff _).mpr ⟨1, hV, one_ne_zero⟩,
    inf_le_left, ?_, closedCut hclosed f X, (Nat.add_le_add_right hinc _).trans_lt hc.small⟩,
    hinc, hdim⟩
  intro eq
  rw [eq, show E = ambient S from rfl] at hdim
  omega

-- A cell with the smallest dimension among counterexamples must fit inside
-- a preceding kernel. The finite pair estimate then decreases its dimension.

theorem boundedRank {S F X : Submodule K L} (hf : Kernel S F)
    (ht : ∀ G, Kernel S G → inc S G < inc S F → F ≤ G)
    (hc : Cell S X) (he : inc S X ≤ inc S F) : finrank K F ≤ finrank K X := by
  rcases he.eq_or_lt with he | he
  · exact hf.least hc he
  obtain ⟨G, hg, eq⟩ := chooseKernel hc
  have := hg.cell.finite
  exact (Submodule.finrank_mono (ht G hg (eq.trans_lt he))).trans (hg.least hc eq.symm)

theorem kernelField {S F : Submodule K L} [Module.Finite K S] (hS : (1 : L) ∈ S)
    (hf : Kernel S F)
    (ht : ∀ G, Kernel S G → inc S G < inc S F → F ≤ G) : FieldSpace F := by
  have := hf.cell.finite
  refine ⟨hf.one, Submodule.mul_le.mpr ?_⟩
  intro x hx y hy
  by_contra hn
  obtain ⟨f, hv, hn⟩ := separate hf.cell.closed hn
  let Z := cut f S F F
  have h₁ : (1 : L) ∈ Z := ⟨hf.one, memAnn.mpr fun a ha => by rw [one_mul]; exact hv a ha⟩
  have h₂ : x ∉ Z := fun h => hn (memAnn.mpr fun s hs => by
    rw [mul_assoc]
    exact memAnn.mp h.2 _ (Submodule.mul_mem_mul hy hs))
  have h₃ : Z < F := lt_of_le_not_ge inf_le_left (fun h => h₂ (h hx))
  have hb := cutBound f S F F hS
  have hc := smallCell hf h₃.le ((Submodule.ne_bot_iff _).mpr ⟨1, h₁, one_ne_zero⟩)
    (closedCut hf.cell.closed f F) (by unfold Z; omega)
  exact (Submodule.finrank_lt_finrank_of_lt h₃).not_ge
    (boundedRank hf ht hc (by unfold Z; omega))

theorem actionBound {S F X : Submodule K L} (hp : Prior S F)
    (ht : ∀ G, Kernel S G → inc S G < inc S F → F ≤ G)
    (hc : Cell S X) (hx : (1 : L) ∈ X) (hn : ¬ F ≤ X) : inc S F ≤ inc S X := by
  apply le_of_not_gt
  intro he
  obtain ⟨G, hg, eq⟩ := chooseKernel hc
  have hl := eq.trans_lt he
  apply hn
  intro x hx'
  rw [← mul_one x]
  exact (hp G hg hl).2.1 X hc eq.symm (Submodule.mul_mem_mul (ht G hg hl hx') hx)

theorem kernelAction {S F : Submodule K L} [Module.Finite K S] (hS : (1 : L) ∈ S)
    (hf : Kernel S F) (hp : Prior S F)
    (ht : ∀ G, Kernel S G → inc S G < inc S F → F ≤ G) :
    ∀ X, Cell S X → inc S X = inc S F → F * X ≤ X := by
  classical
  intro X₀ hc₀ he₀
  by_contra hn₀
  let Q (n : ℕ) := ∃ Y, Cell S Y ∧ inc S Y = inc S F ∧ ¬ F * Y ≤ Y ∧ finrank K Y = n
  have hex : ∃ n, Q n := ⟨_, X₀, hc₀, he₀, hn₀, rfl⟩
  obtain ⟨Y, hy, he, hn, hd⟩ := Nat.find_spec hex
  obtain ⟨y, hy', hn', hx, hbad⟩ := normalizedBad hn
  let X := shift y⁻¹ Y
  have hy'' : y ∈ IntermediateField.adjoin K (S : Set L) := hy.inside hy'
  have hc : Cell S X := cellShift hy (show y⁻¹ ∈ ambient S from (IntermediateField.adjoin K (S : Set L)).inv_mem hy'') (inv_ne_zero hn')
  have heX : inc S X = inc S F := (shiftInc (inv_ne_zero hn') S Y).trans he
  have hdX : finrank K X = Nat.find hex := (shiftDim (inv_ne_zero hn') Y).trans hd
  have := hf.cell.finite
  have := hc.finite
  have hmin (Z : Submodule K L) (hz : Cell S Z) (hz1 : (1 : L) ∈ Z)
      (hnz : ¬ F ≤ Z) (hb : inc S Z ≤ inc S F) : finrank K X ≤ finrank K Z := by
    rw [hdX]
    apply Nat.find_min' hex
    refine ⟨Z, hz, le_antisymm hb (actionBound hp ht hz hz1 hnz), ?_, rfl⟩
    intro h
    apply hnz
    intro a ha
    rw [← mul_one a]
    exact h (Submodule.mul_mem_mul ha hz1)
  let U := sat S (X ⊔ F)
  have hxu : X ≤ U := le_sup_left.trans (leSat S _)
  have hfu : F ≤ U := le_sup_right.trans (leSat S _)
  have h₁ : X ⊓ F ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨1, ⟨hx, hf.one⟩, one_ne_zero⟩
  have h₂ : X ⊓ F < F := lt_of_le_not_ge inf_le_right (fun h => hbad (h.trans inf_le_left))
  have h₃ : inc S F < inc S (X ⊓ F) := by
    apply lt_of_not_ge
    intro hb
    have hci := smallCell hf h₂.le h₁ (closedInf hc.closed hf.cell.closed) hb
    exact (Submodule.finrank_lt_finrank_of_lt h₂).not_ge (boundedRank hf ht hci hb)
  have hsum := sumBound (X := X) (Y := F) hS
  have hu : inc S U < inc S F := by unfold U; omega
  have hfin : Module.Finite K U := satFinite hS
  have heU : U ≤ ambient S := by
    intro a ha
    have hh := memSat.mp ha 1 hS
    rw [mul_one] at hh
    have hle : (X ⊔ F) * S ≤ ambient S := by
      apply Submodule.mul_le.mpr
      intro a ha s hs
      exact (IntermediateField.adjoin K (S : Set L)).mul_mem (show a ∈ IntermediateField.adjoin K (S : Set L) from
        sup_le hc.inside hf.cell.inside ha) (IntermediateField.subset_adjoin K _ hs)
    exact hle hh
  have hu' : U ≠ ambient S := by
    intro he'
    have hE : Module.Finite K (ambient S) := by rw [← he']; exact hfin
    obtain ⟨V, hv, hb, hd⟩ := ambientDual hS hc
    have hmin' := boundedRank hf ht hv (hb.trans heX.le)
    have hsm := sumSmall (show inc S F < finrank K S from by have := hf.cell.small; omega)
      (show F ⊓ X ≠ ⊥ from by rw [inf_comm]; exact h₁)
    rw [sup_comm, ← satMul S (X ⊔ F), show sat S (X ⊔ F) = ambient S from he',
      ambientProduct hS] at hsm
    omega
  have hcu : Cell S U := ⟨hfin, (Submodule.ne_bot_iff _).mpr ⟨1, hxu hx, one_ne_zero⟩,
    heU, hu', satClosed S _, by have := hf.cell.small; omega⟩
  obtain ⟨G, hg, eq⟩ := chooseKernel hcu
  have hl := eq.trans_lt hu
  have fg := (hp G hg hl).1
  have := hg.cell.finite
  have hgu : G ≤ U := by
    intro a ha
    rw [← mul_one a]
    exact (hp G hg hl).2.1 U hcu eq.symm (Submodule.mul_mem_mul ha (hxu hx))
  have hfg := ht G hg hl
  have hxu' : X ≤ G := by
    have hsat : sat S (X ⊔ G) = U := by
      refine le_antisymm ((satMono (sup_le hxu hgu)).trans hcu.closed)
        (satMono (sup_le le_sup_left (hfg.trans le_sup_right)))
    have hb := sumBound (X := X) (Y := G) hS
    rw [hsat] at hb
    have hci : Cell S (X ⊓ G) := ⟨inferInstance,
      (Submodule.ne_bot_iff _).mpr ⟨1, ⟨hx, hg.one⟩, one_ne_zero⟩,
      inf_le_left.trans hc.inside, fun h => hc.proper (le_antisymm hc.inside (h ▸ inf_le_left)),
      closedInf hc.closed hg.cell.closed, by have := hc.small; omega⟩
    have hd := hmin _ hci ⟨hx, hg.one⟩ (fun h => hbad (h.trans inf_le_left)) (by omega)
    exact (Submodule.eq_of_le_of_finrank_le (inf_le_left : X ⊓ G ≤ X) hd).symm.le.trans inf_le_right
  have hUG : U = G := le_antisymm ((satMono (sup_le hxu' hfg)).trans hg.cell.closed) hgu
  have hex' : ∃ H, Kernel S H ∧ inc S G < inc S H ∧ (H = F ∨ inc S H < inc S F) ∧
      ∀ J, Kernel S J → inc S G < inc S J → inc S H ≤ inc S J := by
    obtain ⟨H, hh, hh', hhF, hnext⟩ := lowerMin (F := F) ⟨F, hf, hl, le_rfl⟩
    rcases hhF.eq_or_lt with he' | he'
    · exact ⟨F, hf, hl, Or.inl rfl, fun J hj hj' => he'.symm.trans_le (hnext J hj hj')⟩
    · exact ⟨H, hh, hh', Or.inr he', hnext⟩
  obtain ⟨H, hh, hh', hhF, hnext⟩ := hex'
  have := hh.cell.finite
  have hFH : F ≤ H := by
    rcases hhF with rfl | he'
    · exact le_rfl
    · exact ht H hh he'
  have hHG : H ≤ G := by
    rcases hhF with rfl | he'
    · exact hfg
    · exact (hp H hh he').2.2 G hg hh'
  have hdim : finrank K H < finrank K X := by
    have hlt : H < G := lt_of_le_of_ne hHG (fun h => hh'.ne (congrArg (inc S) h.symm))
    have hgap := productGap hh (by
      rcases hhF with rfl | he'
      · exact kernelField hS hf ht
      · exact (hp H hh he').1) hlt ((productMono hHG le_rfl).trans fg.2)
    have hsm := sumSmall (show inc S X < finrank K S from by have := hc.small; omega) h₁
    rw [← satMul S (X ⊔ F), show sat S (X ⊔ F) = G from hUG] at hsm
    have := finiteProduct H S
    have hle := Submodule.finrank_mono (productMono hFH (le_rfl : S ≤ S))
    omega
  obtain ⟨Z, W, hz, hz1, hzn, hw, hwn, hzc, hwc, hb⟩ :=
    crossCut hS hc hh.cell hx hh.one hFH hbad hdim.le
  have hw' : inc S H ≤ inc S W := by
    apply le_of_not_gt
    intro h
    have hcw : Cell S W := ⟨Submodule.finiteDimensional_of_le hw.le, hwn,
      hw.le.trans hc.inside, fun h => hc.proper (le_antisymm hc.inside (h ▸ hw.le)),
      hwc, by have := hc.small; have := hh.cell.small; omega⟩
    have hlt : W < G := lt_of_le_not_ge (hw.le.trans hxu') (fun h => hw.not_ge (hxu'.trans h))
    have hlow := belowBound hp hg hl hcw hlt
    obtain ⟨J, hj, eq⟩ := chooseKernel hcw
    exact h.not_ge ((hnext J hj (hlow.trans_eq eq.symm)).trans_eq eq)
  have hcz : Cell S Z := ⟨Submodule.finiteDimensional_of_le hz,
    (Submodule.ne_bot_iff _).mpr ⟨1, hz1, one_ne_zero⟩, hz.trans hh.cell.inside,
    fun h => hh.cell.proper (le_antisymm hh.cell.inside (h ▸ hz)),
    hzc, by have := hf.cell.small; omega⟩
  exact hdim.not_ge ((hmin Z hcz hz1 hzn (by omega)).trans (Submodule.finrank_mono hz))

theorem kernelTheorem {S F : Submodule K L} [Module.Finite K S] (hS : (1 : L) ∈ S)
    (hf : Kernel S F) : Established S F := by
  generalize eq : inc S F = n
  induction n using Nat.strong_induction_on generalizing F with
  | h n ih =>
    have hp : Prior S F := fun G hg hl => ih (inc S G) (hl.trans_eq eq) (F := G) hg rfl
    have ht := lowerContainment hS hf hp
    exact ⟨kernelField hS hf ht, kernelAction hS hf hp ht, ht⟩

-- Apply the kernel theorem in the field generated by S, then to every slice.

theorem largeElement {F : Submodule K L} [Module.Finite K F] (h : 1 < finrank K F) :
    ∃ z ∈ F, z ∉ (⊥ : IntermediateField K L) := by
  by_contra hn
  have he : F ≤ (⊥ : IntermediateField K L).toSubmodule := fun z hz =>
    by_contra fun hz' => hn ⟨z, hz, hz'⟩
  have : Module.Finite K (⊥ : IntermediateField K L).toSubmodule :=
    inferInstanceAs (Module.Finite K (⊥ : IntermediateField K L))
  have hd := Submodule.finrank_mono he
  change finrank K F ≤ finrank K (⊥ : IntermediateField K L) at hd
  rw [IntermediateField.finrank_bot] at hd
  omega

theorem uniformElement {S : Submodule K L} [Module.Finite K S] (hS : (1 : L) ∈ S)
    (hd : 1 < finrank K S) :
    ∃ z : L, z ∉ (⊥ : IntermediateField K L) ∧
      ∀ X : Submodule K L, Module.Finite K X → X ≠ ⊥ → X ≤ ambient S →
        inc S X + 1 < finrank K S → z ∈ stabilizer (X * S) := by
  classical
  have h₁ : ∃ z ∈ ambient S, z ∉ (⊥ : IntermediateField K L) ∧
      ∀ Y, Cell S Y → z ∈ stabilizer Y := by
    let Q (n : ℕ) := ∃ F, Kernel S F ∧ inc S F = n
    by_cases he : ∃ n, Q n
    · obtain ⟨n, F, hf, hfn⟩ := he
      have hle : n ≤ finrank K S := by have := hf.cell.small; omega
      obtain ⟨G, hg, hg'⟩ := Nat.findGreatest_spec (P := Q) hle ⟨F, hf, hfn⟩
      have := hg.cell.finite
      have := finiteProduct G S
      have hle' : S ≤ G * S := by
        intro s hs
        rw [← one_mul s]
        exact Submodule.mul_mem_mul hg.one hs
      have hdim := Submodule.finrank_mono hle'
      have hsmall := hg.cell.small
      unfold inc at hsmall
      obtain ⟨z, hz, hn⟩ := largeElement (show 1 < finrank K G by omega)
      refine ⟨z, hg.cell.inside hz, hn, ?_⟩
      intro Y hy
      obtain ⟨H, hh, eq⟩ := chooseKernel hy
      have hh' : inc S H ≤ inc S G := by
        rw [hg']
        exact Nat.le_findGreatest (P := Q) (by have := hh.cell.small; omega) ⟨H, hh, rfl⟩
      rcases hh'.eq_or_lt with h | h
      · exact stabMem.mpr fun y hy' =>
          (kernelTheorem hS hg).2.1 Y hy (eq.symm.trans h) (Submodule.mul_mem_mul hz hy')
      · exact stabMem.mpr fun y hy' =>
          (kernelTheorem hS hh).2.1 Y hy eq.symm
            (Submodule.mul_mem_mul ((kernelTheorem hS hg).2.2 H hh h hz) hy')
    · obtain ⟨z, hz, hn⟩ := largeElement hd
      refine ⟨z, IntermediateField.subset_adjoin K _ hz, hn, ?_⟩
      intro Y hy
      obtain ⟨F, hf, _⟩ := chooseKernel hy
      exact (he ⟨_, F, hf, rfl⟩).elim
  obtain ⟨z, hz, hn, hstab⟩ := h₁
  refine ⟨z, hn, ?_⟩
  intro X hx hnX hX hb
  have hfin := satFinite (X := X) hS
  have hle : sat S X ≤ ambient S := by
    intro y hy
    have hh := memSat.mp hy 1 hS
    rw [mul_one] at hh
    have hprod : X * S ≤ ambient S := by
      rw [← ambientProduct hS]
      exact productMono hX le_rfl
    exact hprod hh
  have hst : z ∈ stabilizer (sat S X) := by
    by_cases he : sat S X = ambient S
    · rw [he]
      exact stabMem.mpr fun x hx =>
        (IntermediateField.adjoin K (S : Set L)).mul_mem (show z ∈ IntermediateField.adjoin K (S : Set L) from hz) (show x ∈ IntermediateField.adjoin K (S : Set L) from hx)
    · exact hstab _ ⟨hfin, fun h => hnX (le_bot_iff.mp (h ▸ leSat S X)),
        hle, he, satClosed S X, (Nat.add_le_add_right (satInc hS) _).trans_lt hb⟩
  rw [← satMul S X]
  apply stabMem.mpr
  intro y hy
  refine Submodule.mul_induction_on (C := fun a => z * a ∈ sat S X * S) hy ?_ ?_
  · intro a ha b hb
    rw [← mul_assoc]
    exact Submodule.mul_mem_mul (stabMem.mp hst a ha) hb
  · intro a b ha hb
    rw [mul_add]
    exact (sat S X * S).add_mem ha hb

theorem sliceEstimate {S T : Submodule K L} [Module.Finite K S] [Module.Finite K T]
    (hS : (1 : L) ∈ S) {t : L} (ht : t ∈ T) (hn : t ≠ 0) :
    ∃ X : Submodule K L, Module.Finite K X ∧ (1 : L) ∈ X ∧ X ≤ ambient S ∧
      shift t X ≤ T ∧ inc S X ≤ inc S T := by
  let D := T ⊓ shift t (ambient S)
  let X := shift t⁻¹ D
  have hfin : Module.Finite K X := shiftFinite _ _
  have he : shift t X = D := by
    have hh := shiftInv (inv_ne_zero hn) D
    rw [inv_inv] at hh
    exact hh
  have hle : X ≤ ambient S := by
    intro x hx
    have hh : t * x ∈ D := he ▸ memShift.mpr ⟨x, hx, rfl⟩
    obtain ⟨y, hy, heq⟩ := memShift.mp hh.2
    rwa [← mul_left_cancel₀ hn heq]
  have h1 : (1 : L) ∈ X := by
    refine memShift.mpr ⟨t, ⟨ht, memShift.mpr ⟨1, ?_, mul_one t⟩⟩, inv_mul_cancel₀ hn⟩
    exact one_mem (IntermediateField.adjoin K (S : Set L))
  have hsub : shift t X ≤ T := he.trans_le inf_le_left
  refine ⟨X, hfin, h1, hle, hsub, ?_⟩
  have := finiteProduct X S
  have := finiteProduct T S
  have := shiftFinite t (X * S)
  have := shiftFinite t X
  have hle' : shift t (X * S) ≤ shift t (ambient S) := by
    have hprod : X * S ≤ ambient S := by
      rw [← ambientProduct hS]
      exact productMono hle le_rfl
    exact productMono le_rfl hprod
  have hi : T ⊓ shift t (X * S) ≤ shift t X := he.symm ▸ inf_le_inf le_rfl hle'
  have hu : T ⊔ shift t (X * S) ≤ T * S := by
    rw [shiftMul]
    exact sup_le (selfLe hS T) (productMono hsub le_rfl)
  have h₁ := Submodule.finrank_mono hu
  have h₂ := Submodule.finrank_mono hi
  have h₃ := Submodule.finrank_sup_add_finrank_inf_eq T (shift t (X * S))
  rw [shiftDim hn] at h₂
  rw [shiftDim hn] at h₃
  unfold inc
  omega

theorem normalizedProduct {S T : Submodule K L} [Module.Finite K S] [Module.Finite K T]
    (hS : (1 : L) ∈ S) (ht : T ≠ ⊥) (h : finrank K (T * S) + 1 < finrank K T + finrank K S) :
    ∃ z : L, z ∉ (⊥ : IntermediateField K L) ∧ z ∈ stabilizer (T * S) := by
  have := finiteProduct T S
  have hle := Submodule.finrank_mono (selfLe hS T)
  obtain ⟨z, hn, hz⟩ := uniformElement hS (by omega)
  refine ⟨z, hn, stabMem.mpr ?_⟩
  intro a ha
  refine Submodule.mul_induction_on (C := fun u => z * u ∈ T * S) ha ?_ ?_
  · intro t ht s hs
    by_cases h0 : t = 0
    · rw [h0, zero_mul, mul_zero]
      exact (T * S).zero_mem
    obtain ⟨X, hfin, h1, hle, hsub, hb⟩ := sliceEstimate hS ht h0
    have hsmall : inc S X + 1 < finrank K S := by unfold inc at hb ⊢; omega
    have hst := hz X hfin ((Submodule.ne_bot_iff _).mpr ⟨1, h1, one_ne_zero⟩) hle hsmall
    have hh := stabMem.mp hst _ (Submodule.mul_mem_mul h1 hs)
    rw [one_mul] at hh
    have he : t * (z * s) ∈ shift t (X * S) := memShift.mpr ⟨_, hh, rfl⟩
    rw [shiftMul, ← mul_assoc, mul_comm t z, mul_assoc] at he
    exact productMono hsub le_rfl he
  · intro a b ha hb
    rw [mul_add]
    exact (T * S).add_mem ha hb

theorem trivialStabilizer {A B : Submodule K L} [Module.Finite K A] [Module.Finite K B]
    (ha : A ≠ ⊥) (hb : B ≠ ⊥) (h : stabilizer (A * B) ≤ (⊥ : IntermediateField K L).toSubmodule) :
    finrank K A + finrank K B ≤ finrank K (A * B) + 1 := by
  by_contra hnot
  obtain ⟨b, hb', hn⟩ := (Submodule.ne_bot_iff _).mp hb
  have := shiftFinite b⁻¹ B
  have h1 : (1 : L) ∈ shift b⁻¹ B := memShift.mpr ⟨b, hb', inv_mul_cancel₀ hn⟩
  have hlt : finrank K (A * shift b⁻¹ B) + 1 < finrank K A + finrank K (shift b⁻¹ B) := by
    rw [mul_comm A, ← shiftMul, mul_comm B, shiftDim (inv_ne_zero hn), shiftDim (inv_ne_zero hn)]
    omega
  obtain ⟨z, hz, hst⟩ := normalizedProduct h1 ha hlt
  rw [mul_comm A, ← shiftMul, mul_comm B] at hst
  apply hz
  apply h
  intro x hx
  have he := stabMem.mp hst _ (memShift.mpr ⟨x, hx, rfl⟩)
  obtain ⟨u, hu, he⟩ := memShift.mp he
  rw [← mul_assoc, mul_comm z, mul_assoc] at he
  rwa [← mul_left_cancel₀ (inv_ne_zero hn) he]

-- Change the scalar field to the stabilizer of the product.

theorem towerDim (M : IntermediateField K L) (U : Submodule M L) :
    finrank K M * finrank M U = finrank K (U.restrictScalars K) :=
  Module.finrank_mul_finrank K M U

theorem towerBound (M : IntermediateField K L) [Module.Finite K M]
    (A B : Submodule K L) [Module.Finite K A] [Module.Finite K B]
    (ha : A ≠ ⊥) (hb : B ≠ ⊥) (hm : M.toSubmodule = stabilizer (A * B)) :
    finrank K (M.toSubmodule * A) + finrank K (M.toSubmodule * B) ≤
      finrank K (A * B) + finrank K M := by
  let D := M.toSubmodule
  have : Module.Finite K D := inferInstanceAs (Module.Finite K M)
  have h1 : (1 : L) ∈ D := M.one_mem
  have hd : D * D = D := by
    refine le_antisymm (Submodule.mul_le.mpr fun _ a _ b => M.mul_mem a b) (selfLe h1 D)
  have hp : D * (A * B) = A * B := by
    refine le_antisymm ?_ (by rw [mul_comm D]; exact selfLe h1 _)
    apply Submodule.mul_le.mpr
    intro x hx y hy
    exact stabMem.mp (hm ▸ hx) y hy
  have hstable (X : Submodule K L) : D * (D * X) ≤ D * X := by rw [← mul_assoc, hd]
  let U := lifted M (D * A) (hstable A)
  let V := lifted M (D * B) (hstable B)
  have hU : U.restrictScalars K = D * A := rfl
  have hV : V.restrictScalars K = D * B := rfl
  have hUV : (U * V).restrictScalars K = A * B := by
    rw [Submodule.restrictScalars_mul, hU, hV, mul_mul_mul_comm, hd, hp]
  have hfinU : Module.Finite K U := by
    have hfin : Module.Finite K (U.restrictScalars K) := by rw [hU]; exact finiteProduct D A
    exact hfin
  have hfinV : Module.Finite K V := by
    have hfin : Module.Finite K (V.restrictScalars K) := by rw [hV]; exact finiteProduct D B
    exact hfin
  have : Module.Finite M U := Module.Finite.of_restrictScalars_finite K M U
  have : Module.Finite M V := Module.Finite.of_restrictScalars_finite K M V
  have hnU : U ≠ ⊥ := by
    intro he
    apply ha
    apply le_bot_iff.mp
    have hle : A ≤ U.restrictScalars K := by rw [hU, mul_comm]; exact selfLe h1 A
    rw [he] at hle
    exact hle
  have hnV : V ≠ ⊥ := by
    intro he
    apply hb
    apply le_bot_iff.mp
    have hle : B ≤ V.restrictScalars K := by rw [hV, mul_comm]; exact selfLe h1 B
    rw [he] at hle
    exact hle
  have ht : stabilizer (U * V) ≤ (⊥ : IntermediateField M L).toSubmodule := by
    intro x hx
    have hmem : x ∈ M := by
      apply (show stabilizer (A * B) ≤ D by exact hm.ge)
      apply stabMem.mpr
      intro y hy
      rw [← hUV] at hy ⊢
      exact stabMem.mp hx _ hy
    exact IntermediateField.mem_bot.mpr ⟨⟨x, hmem⟩, rfl⟩
  have hbound := Nat.mul_le_mul_left (finrank K M) (trivialStabilizer hnU hnV ht)
  rw [mul_add, mul_add, mul_one, towerDim M U, towerDim M V, towerDim M (U * V),
    hU, hV, hUV] at hbound
  exact hbound

theorem growthBound (M : IntermediateField K L) [Module.Finite K M]
    (A : Submodule K L) [Module.Finite K A] {a : L} (ha : a ∈ A) (hn : a ≠ 0) :
    finrank K A + finrank K M ≤ finrank K (M.toSubmodule * A) +
      finrank K (M.toSubmodule.map (Algebra.lmul K L a) ⊓ A : Submodule K L) := by
  have : Module.Finite K M.toSubmodule := inferInstanceAs (Module.Finite K M)
  have := finiteProduct M.toSubmodule A
  have he : M.toSubmodule.map (Algebra.lmul K L a) = shift a M.toSubmodule := by
    ext x
    exact memShift.symm
  rw [he]
  have := shiftFinite a M.toSubmodule
  have hle : shift a M.toSubmodule ⊔ A ≤ M.toSubmodule * A := by
    apply sup_le
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := memShift.mp hx
      rw [mul_comm a]
      exact Submodule.mul_mem_mul hy ha
    · rw [mul_comm]
      exact selfLe M.one_mem A
  have h₁ := Submodule.finrank_mono hle
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq (shift a M.toSubmodule) A
  rw [shiftDim hn] at h₂
  change finrank K (shift a M.toSubmodule ⊔ A : Submodule K L) + _ =
    finrank K M + finrank K A at h₂
  omega

theorem properBound (A B : Submodule K L) [Module.Finite K A] [Module.Finite K B]
    (ha : A ≠ ⊥) (hb : B ≠ ⊥) (h : IntersectionBound K L A B) (hp : A * B ≠ ⊤) :
    finrank K A + finrank K B ≤ finrank K (A * B) + 1 := by
  have := finiteProduct A B
  have hnon : A * B ≠ ⊥ := fun he => (Submodule.mul_eq_bot.mp he).elim ha hb
  have := stabFinite hnon
  let M := asField (stabilizer (A * B)) (stabField (A * B))
  have hM : M.toSubmodule = stabilizer (A * B) := rfl
  have hfin : Module.Finite K M := by change Module.Finite K (stabilizer (A * B)); infer_instance
  by_cases hbot : M = ⊥
  · exact trivialStabilizer ha hb (hM.ge.trans (by rw [hbot]))
  have htop : M ≠ ⊤ := by
    intro he
    apply hp
    apply eq_top_iff.mpr
    obtain ⟨x, hx, hn⟩ := (Submodule.ne_bot_iff _).mp hnon
    intro y _
    have hy : y * x⁻¹ ∈ M := by rw [he]; exact IntermediateField.mem_top
    have hmem := stabMem.mp (show y * x⁻¹ ∈ stabilizer (A * B) from hy) x hx
    rwa [inv_mul_cancel_right₀ hn] at hmem
  obtain ⟨a, ha', hna⟩ := (Submodule.ne_bot_iff _).mp ha
  obtain ⟨b, hb', hnb⟩ := (Submodule.ne_bot_iff _).mp hb
  have h₁ := towerBound M A B ha hb hM
  have h₂ := growthBound M A ha' hna
  have h₃ := growthBound M B hb' hnb
  have h₄ := h a b M hbot htop hfin
  omega

theorem conclusion :
    ∀ (K L : Type*) [Field K] [Field L] [Algebra K L]
      (A B : Submodule K L) [Module.Finite K A] [Module.Finite K B],
      0 < Module.finrank K A → 0 < Module.finrank K B →
      IntersectionBound K L A B →
      ((A * B = ⊤) ∨
        Module.finrank K A + Module.finrank K B - 1 ≤ Module.finrank K (A * B)) ∧
      (Module.finrank K A + Module.finrank K B - 1 ≤ Module.finrank K (A * B) ↔
        ¬ Module.Finite K L ∨
          Module.finrank K A + Module.finrank K B ≤ Module.finrank K L + 1) := by
  intro K L _ _ _ A B _ _ ha hb h
  have hA : A ≠ ⊥ := fun e => by rw [e, finrank_bot] at ha; omega
  have hB : B ≠ ⊥ := fun e => by rw [e, finrank_bot] at hb; omega
  have hfin := finiteProduct A B
  refine ⟨?_, ?_, ?_⟩
  · by_cases he : A * B = ⊤
    · exact Or.inl he
    · have hp := properBound A B hA hB h he
      exact Or.inr (by omega)
  · intro hb'
    by_cases he : Module.Finite K L
    · have hp := Submodule.finrank_le (A * B)
      exact Or.inr (by omega)
    · exact Or.inl he
  · intro he
    by_cases hp : A * B = ⊤
    · have htop : Module.Finite K (⊤ : Submodule K L) := by rw [← hp]; exact hfin
      have hL : Module.Finite K L := Module.Finite.equiv Submodule.topEquiv
      rw [hp, finrank_top]
      have hd := he.resolve_left (not_not.mpr hL)
      omega
    · have hb' := properBound A B hA hB h hp
      omega

end OMA.S_mo_472264_c2

theorem OMA.solution : type_of% @OMA.S_mo_472264_c2.main := by
  exact OMA.S_mo_472264_c2.conclusion
