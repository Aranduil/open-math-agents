import OMAReductions.R_Erdos208_erdos_208_parts_i_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Coordinates
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open OAI.NumberTheory.ABC.Decoder (Root)
variable {d s : ℕ} {B : Shape d s}
public structure Slot (B : Shape d s) where
  root : Root d
  idx : Fin s
  lt : idx.val < B.jump root
  deriving DecidableEq
theorem Slot.ext {x y : Slot B} (hr : x.root = y.root) (hi : x.idx = y.idx) : x = y := by
  cases x
  cases y
  cases hr
  cases hi
  rfl
public instance : Fintype (Slot B) := Fintype.ofInjective
  (fun v => (v.root, v.idx)) (fun _ _ h => Slot.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
public def Slot.central (B : Shape d s) [NeZero d] (j : Fin s) : Slot B :=
  ⟨Root.top d, j, by simp⟩
public def smallWt (p : ℕ) (v : Slot B) : ℝ :=
  (p : ℝ)^v.idx.val
public def carnot (p : ℕ) (v : Slot B) : ℝ :=
  v.root.step * smallWt p v
public abbrev Ambient (p : ℕ) (B : Shape d s) (q : ℕ) :=
  {m : Slot B →₀ ℕ // Finsupp.weight (carnot p) m ≤ 4 * (d:ℝ)^2 * q * (p:ℝ)^(s-1)}
public abbrev Aperture (p : ℕ) (B : Shape d s) (q : ℕ) (a : ℝ) :=
  {m : Slot B →₀ ℕ // Finsupp.weight (smallWt p) m ≤ a * q * (p:ℝ)^(s-1)}
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.NormalForm
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open OAI.LinearAlgebra MvPolynomial OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Decoder (G central)
variable {d s : ℕ}
public def centerVar (p : ℕ) (B : Shape d s) [NeZero d] :
    W p s (MvPolynomial (Slot B) (ZMod p)) :=
  W.mk fun j => X (Slot.central B j)
public structure Orbit (p : ℕ) (B : Shape d s) [NeZero d] [Fact p.Prime] [NeZero s] where
  point : Reduct d s p → Slot B → MvPolynomial (Slot B) (ZMod p)
  tri g (n m : Slot B →₀ ℕ) :
    Finsupp.weight (carnot p) n ≤ Finsupp.weight (carnot p) m →
      (aeval (point g) (monomial n (1 : ZMod p))).coeff m = if n = m then 1 else 0
  center (g : Reduct d s p) : ∃ θ : W p s (MvPolynomial (Slot B) (ZMod p)),
    WDeg (carnot p) d θ ∧ ∀ y : W p s (ZMod p),
      W.map (aeval (point (g * central d y))) θ
        = W.map C y + centerVar p B
  curve (g : G d (Polynomial (W p s (ZMod p)))) (D : ℕ) (hg : Horizontal B g D)
      (t : W p s (ZMod p)) :
    ∃ path : Slot B → MvPolynomial (Option (Slot B)) (ZMod p),
      (∀ v, Deg (fun j => Option.elim j 1 (carnot p)) (D * carnot p v) (path v)) ∧
      (∀ v, aeval (fun j => Option.elim j (C (W.base t)) X) (path v) =
        point (Unitriangular.map (Polynomial.evalRingHom t) g) v) ∧
      ∀ x : W p s (ZMod p), ∃ change : Slot B → MvPolynomial (Option (Slot B)) (ZMod p),
        (∀ v, Low (fun j => Option.elim j 1 (smallWt p)) (smallWt p v) (change v)) ∧
        ∀ v, aeval (fun j => Option.elim j (C (W.base x) + X none)
          (fun u => X (some u))) (path v) =
            aeval change (point (Unitriangular.map (Polynomial.evalRingHom x) g) v)
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Cosets
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.NormalForm
open OAI.LinearAlgebra OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Decoder hiding Slot smallWt carnot
open OAI.NumberTheory.ABC.Decoder.NormalForm (lo hi slot_lo slot_hi lo_add_hi lo_hi_add)
variable {p d s : ℕ} [Fact p.Prime]
  {R S F : Type*} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S]
variable {B : Shape d s} {l h : G d (W p s R)}
 section
public def IsL (B : Shape d s) (l : G d (W p s R)) : Prop :=
  ∀ (r : Root d) (j : Fin s), B.jump r ≤ j.val → (entry l r).slot j = 0
public def IsH (B : Shape d s) (h : G d (W p s R)) : Prop :=
  ∀ r : Root d, W.Starts (B.jump r) (entry h r)
theorem IsH.one : IsH B (1 : G d (W p s R)) := by
  intro r
  rw [entry_one]
  exact W.Starts.zero
theorem IsL.map (hl : IsL B l) (f : F) : IsL B (Unitriangular.map (W.map f) l) := by
  intro r j hj
  rw [entry_map, W.slot_map, hl r j hj, map_zero]
theorem IsH.map (hh : IsH B h) (f : F) : IsH B (Unitriangular.map (W.map f) h) := by
  intro r j hj
  rw [entry_map, W.slot_map, hh r j hj, map_zero]
theorem IsL.central_mul [NeZero d] (hl : IsL B l) (y : W p s R) :
    IsL B (central d y * l) := by
  intro r j hj
  have h : Root.top d ≠ r := by
    rintro rfl
    rw [B.jump_top] at hj
    exact j.isLt.not_ge hj
  rw [entry_central_mul, if_neg h, zero_add, hl r j hj]
theorem IsH.mul [CharP R p] {h₁ h₂ : G d (W p s R)}
    (hh₁ : IsH B h₁) (hh₂ : IsH B h₂) : IsH B (h₁ * h₂) := by
  intro r
  rw [entry_mul]
  refine ((hh₁ r).add (hh₂ r)).add (W.Starts.sum fun k _ => ?_)
  rw [← B.jump_add r k]
  exact (hh₁ _).mul (hh₂ _)
end
public def splice (B : Shape d s) (g : G d (W p s R)) (r : Root d) : W p s R :=
  entry g r - ∑ k, lo (B.jump (r.left k)) (splice B g (r.left k)) *
    hi (B.jump (r.right k)) (splice B g (r.right k))
termination_by r.step
decreasing_by
  · exact r.step_left_lt k
  · exact r.step_right_lt k
theorem splice_eq (g : G d (W p s R)) (r : Root d) :
    splice B g r = entry g r - ∑ k, lo (B.jump (r.left k)) (splice B g (r.left k)) *
      hi (B.jump (r.right k)) (splice B g (r.right k)) := by
  rw [splice]
public def N (B : Shape d s) (g : G d (W p s R)) : G d (W p s R) :=
  G.ofEntry fun r => lo (B.jump r) (splice B g r)
public def tail (B : Shape d s) (g : G d (W p s R)) : G d (W p s R) :=
  G.ofEntry fun r => hi (B.jump r) (splice B g r)
theorem entry_N (g : G d (W p s R)) (r : Root d) :
    entry (N B g) r = lo (B.jump r) (splice B g r) :=
  entry_ofEntry _ _
theorem entry_tail (g : G d (W p s R)) (r : Root d) :
    entry (tail B g) r = hi (B.jump r) (splice B g r) :=
  entry_ofEntry _ _
theorem isL_N (B : Shape d s) (g : G d (W p s R)) : IsL B (N B g) := by
  intro r j hj
  rw [entry_N, slot_lo, if_neg hj.not_gt]
theorem isH_tail (B : Shape d s) (g : G d (W p s R)) : IsH B (tail B g) := by
  intro r j hj
  rw [entry_tail, slot_hi, if_pos hj]
theorem factor (B : Shape d s) (g : G d (W p s R)) : N B g * tail B g = g := by
  apply entry_ext
  intro r
  rw [entry_mul]
  simp only [entry_N, entry_tail]
  rw [lo_add_hi, splice_eq, sub_add_cancel]
theorem splice_mul (hl : IsL B l) (hh : IsH B h) (r : Root d) :
    splice B (l * h) r = entry l r + entry h r := by
  induction r using (measure Root.step).wf.induction with
  | h r ih =>
    rw [splice_eq, entry_mul, add_sub_assoc, add_eq_left, sub_eq_zero]
    apply Finset.sum_congr rfl
    intro k _
    rw [ih _ (r.step_left_lt k), ih _ (r.step_right_lt k),
      (lo_hi_add (hl _) (hh _)).1, (lo_hi_add (hl _) (hh _)).2]
theorem N_unique (hl : IsL B l) (hh : IsH B h) : N B (l * h) = l := by
  apply entry_ext
  intro r
  rw [entry_N, splice_mul hl hh, (lo_hi_add (hl _) (hh _)).1]
theorem tail_unique (hl : IsL B l) (hh : IsH B h) : tail B (l * h) = h := by
  have hf := factor B (l * h)
  rw [N_unique hl hh] at hf
  exact mul_left_cancel hf
theorem map_N (f : F) (g : G d (W p s R)) :
    Unitriangular.map (W.map f) (N B g) = N B (Unitriangular.map (W.map f) g) := by
  have hf := N_unique ((isL_N B g).map f) ((isH_tail B g).map f)
  rw [← map_mul, factor] at hf
  exact hf.symm
theorem IsL.N_eq_self (hl : IsL B l) : N B l = l := by
  simpa only [mul_one] using N_unique hl .one
section
variable [CharP R p]
theorem N_mul_right (g : G d (W p s R)) (hh : IsH B h) : N B (g * h) = N B g := by
  have hf := N_unique (isL_N B g) ((isH_tail B g).mul hh)
  rw [← mul_assoc, factor] at hf
  exact hf
@[simp] theorem N_mul_N (g g' : G d (W p s R)) : N B (g * N B g') = N B (g * g') := by
  rw [← N_mul_right _ (isH_tail B g'), mul_assoc, factor]
end
public def coords (B : Shape d s) (g : G d (W p s R)) (v : Slot B) : R :=
  (entry g v.root).slot v.idx
public def cell (p : ℕ) [Fact p.Prime] (x : Slot B → R) : G d (W p s R) :=
  G.ofEntry fun r =>
    W.mk fun j => if h : j.val < B.jump r then x ⟨r, j, h⟩ else 0
theorem slot_cell (x : Slot B → R) (r : Root d) (j : Fin s) :
    (entry (cell p x) r).slot j = if h : j.val < B.jump r then x ⟨r, j, h⟩ else 0 := by
  rw [cell, entry_ofEntry]
theorem isL_cell (x : Slot B → R) : IsL B (cell p x) := by
  intro r j hj
  rw [slot_cell, dif_neg hj.not_gt]
@[simp] theorem coords_cell (x : Slot B → R) : coords B (cell p x) = x := by
  funext v
  rw [coords, slot_cell, dif_pos v.lt]
theorem IsL.cell_coords (hl : IsL B l) : cell p (coords B l) = l := by
  apply entry_ext
  intro r
  refine W.ext fun j => ?_
  rw [slot_cell]
  split
  · rfl
  · next h => exact (hl _ _ (not_lt.mp h)).symm
@[simp] theorem N_cell (x : Slot B → R) : N B (cell p x) = cell p x :=
  (isL_cell x).N_eq_self
@[simp] theorem cell_coords_N (g : G d (W p s R)) :
    cell p (coords B (N B g)) = N B g :=
  (isL_N B _).cell_coords
theorem map_coords (f : F) (g : G d (W p s R)) (v : Slot B) :
    f (coords B g v) = coords B (Unitriangular.map (W.map f) g) v := rfl
theorem map_cell (f : F) (x : Slot B → R) :
    Unitriangular.map (W.map f) (cell p x) = cell p (fun v => f (x v)) := by
  apply entry_ext
  intro r
  refine W.ext fun j => ?_
  rw [entry_map, W.slot_map, slot_cell, slot_cell]
  split
  · rfl
  · rw [map_zero]
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.NormalForm
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Weights
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.NormalForm
open OAI.LinearAlgebra MvPolynomial OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Decoder hiding Slot smallWt carnot
open OAI.NumberTheory.ABC.Decoder.NormalForm (lo hi slot_lo slot_hi)
variable {σ R : Type*} [CommRing R]
variable {p d s : ℕ} [Fact p.Prime]
public def HasDegree (w : σ → ℝ) (D : ℝ) (g : G d (W p s (MvPolynomial σ R))) : Prop :=
  ∀ r : Root d, WDeg w (D * r.step) (entry g r)
public def IsSmall (w : σ → ℝ) (g : G d (W p s (MvPolynomial σ R))) : Prop :=
  ∀ r : Root d, WLow w 1 (entry g r)
variable {B : Shape d s} {D : ℝ} {w : σ → ℝ} {g h : G d (W p s (MvPolynomial σ R))}
theorem degree_N {e : Root d → ℝ}
    (hg : ∀ r, WDeg w (e r) (entry g r))
    (hd : ∀ (r : Root d) k, e (r.left k) + e (r.right k) ≤ e r) :
    ∀ r, WDeg w (e r) (entry (N B g) r) := by
  have hlo {x : W p s (MvPolynomial σ R)} {e} (hx : WDeg w e x) (n) : WDeg w e (lo n x) := by
    intro j; rw [slot_lo]
    split
    · exact hx j
    · exact Deg.zero
  have hhi {x : W p s (MvPolynomial σ R)} {e} (hx : WDeg w e x) (n) : WDeg w e (hi n x) := by
    intro j; rw [slot_hi]
    split
    · exact Deg.zero
    · exact hx j
  have bound (r) : WDeg w (e r) (splice B g r) := by
    induction r using (measure Root.step).wf.induction with
    | h r ih =>
      rw [splice_eq]
      refine (hg r).sub (WDeg.sum fun k _ => ?_)
      exact ((hlo (ih _ (r.step_left_lt k)) _).mul
        (hhi (ih _ (r.step_right_lt k)) _)).mono (hd r k)
  intro r
  rw [entry_N]
  exact hlo (bound r) _
theorem HasDegree.normal (hg : HasDegree w D g) : HasDegree w D (N B g) := by
  apply degree_N hg
  intro r k
  rw [← mul_add, ← Nat.cast_add, r.step_add]
theorem IsSmall.normal (hg : IsSmall w g) : IsSmall w (N B g) := by
  simp only [IsSmall, wlow_iff_wdeg_neg] at *
  apply degree_N hg
  intros
  norm_num
variable {x : Slot B → MvPolynomial σ R}
theorem HasDegree.mul (hg : HasDegree w D g) (hh : HasDegree w D h) :
    HasDegree w D (g * h) := by
  intro r
  rw [entry_mul]
  refine ((hg r).add (hh r)).add (WDeg.sum fun k _ => ?_)
  rw [← r.step_add k, Nat.cast_add, mul_add]
  exact (hg _).mul (hh _)
theorem HasDegree.onSlot (hg : HasDegree w D g) (v : Slot B) :
    Deg w (D * carnot p v) (coords B g v) := by
  simpa only [mul_assoc, carnot, coords, smallWt] using hg v.root v.idx
theorem hasDegree_cell (hx : ∀ v, Deg w (D * carnot p v) (x v)) :
    HasDegree w D (cell p x) := by
  intro r j
  rw [slot_cell]
  split
  next h => simpa only [mul_assoc, carnot, smallWt] using hx ⟨r, j, h⟩
  · exact Deg.zero
theorem IsSmall.mul (hg : IsSmall w g) (hh : IsSmall w h) :
    IsSmall w (g * h) := by
  intro r
  rw [entry_mul]
  refine ((hg r).add (hh r)).add (WLow.sum fun k _ => ?_)
  exact ((hg _).mul (hh _)).mono (by norm_num)
theorem IsSmall.onSlot (hg : IsSmall w g) (v : Slot B) :
    Low w (smallWt p v) (coords B g v) := by
  simpa only [one_mul, smallWt, coords] using hg v.root v.idx
theorem isSmall_cell (hx : ∀ v, Low w (smallWt p v) (x v)) :
    IsSmall w (cell p x) := by
  intro r j
  rw [slot_cell, one_mul]
  split
  next h => exact hx ⟨r, j, h⟩
  · exact Low.zero
public def smallIdeal (hw : ∀ i, 0 ≤ w i) : Ideal (W p s (MvPolynomial σ R)) where
  carrier := {y | WLow w 1 y}
  add_mem' := WLow.add
  zero_mem' := WLow.zero
  smul_mem' := by
    intro x y hy
    change WLow w 1 (x * y)
    rw [← zero_add (1 : ℝ)]
    exact (WLow.any hw).mul hy
theorem small_iff (hw : ∀ i, 0 ≤ w i) :
    IsSmall w g ↔ Unitriangular.map (Ideal.Quotient.mk (smallIdeal hw)) g = 1 := by
  constructor
  · intro ha
    apply entry_ext
    intro r
    rw [entry_map, entry_one, Ideal.Quotient.eq_zero_iff_mem]
    exact ha r
  · intro ha r
    change entry g r ∈ smallIdeal hw
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← entry_map, ha, entry_one]
theorem IsSmall.conj (hg : IsSmall w g) (hw : ∀ i, 0 ≤ w i)
    (h : G d (W p s (MvPolynomial σ R))) :
    IsSmall w (h * g * h⁻¹) := by
  rw [small_iff hw, map_mul, map_mul, map_inv, (small_iff hw).mp hg, mul_one, mul_inv_cancel]
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.NormalForm
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.WeightComparison
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open Finsupp OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Decoder (Root degreeBox)
variable {d s : ℕ} {B : Shape d s} (p : ℕ)
theorem Slot.card_le (B : Shape d s) : Fintype.card (Slot B) ≤ d^3 := by
  calc
    _ ≤ Fintype.card (Root d × Fin s) := Fintype.card_le_of_injective
      (fun v => (v.root, v.idx)) (fun _ _ h => Slot.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    _ ≤ _ := by
      rw [Fintype.card_prod, Fintype.card_fin, pow_succ]
      exact Nat.mul_le_mul (Root.card_le d) B.le
theorem smallWt_nonneg (v : Slot B) : 0 ≤ smallWt p v := by unfold smallWt; positivity
theorem smallWt_le_carnot (v : Slot B) : smallWt p v ≤ carnot p v :=
  le_mul_of_one_le_left (smallWt_nonneg ..) (by exact_mod_cast show 1 ≤ _ from v.root.step_pos)
theorem carnot_le (v : Slot B) : carnot p v ≤ d * smallWt p v :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast v.root.step_le) (smallWt_nonneg ..)
theorem weight_smallWt_le (m : Slot B →₀ ℕ) :
    weight (smallWt p) m ≤ weight (carnot p) m :=
  weight_mono (smallWt_le_carnot p) m
theorem weight_carnot_le (m : Slot B →₀ ℕ) :
    weight (carnot p) m ≤ d * weight (smallWt p) m := by
  rw [← weight_smul]
  exact weight_mono (fun v => carnot_le p v) m
variable {p} {q : ℕ} {a : ℝ}
theorem Aperture.carnot_le (ha : a ≤ 1) (m : Aperture p B q a) :
    weight (carnot p) m.val ≤ (d:ℝ)^2 * q * (p:ℝ)^(s-1) := by
  refine (weight_carnot_le ..).trans ?_
  refine (mul_le_mul_of_nonneg_left m.property (Nat.cast_nonneg d)).trans ?_
  rw [← mul_assoc, ← mul_assoc]
  have hs : (d:ℝ) ≤ d^2 := by exact_mod_cast show d ≤ d^2 by nlinarith
  gcongr
  exact (mul_le_of_le_one_right (by positivity) ha).trans hs
public def Aperture.embed (ha : a ≤ 1) : Aperture p B q a ↪ Ambient p B q where
  toFun m := ⟨m.val, by
    refine (m.carnot_le ha).trans ?_
    gcongr
    exact le_mul_of_one_le_left (by positivity) (by norm_num)⟩
  inj' _ _ h := Subtype.ext (congrArg (fun v : Ambient p B q => v.val) h)
@[simp] theorem Aperture.val_embed (ha : a ≤ 1) (m : Aperture p B q a) :
    (Aperture.embed ha m).val = m.val := rfl
public instance : Nonempty (Ambient p B q) :=
  ⟨⟨0, by rw [map_zero]; positivity⟩⟩
theorem Aperture.nonempty (ha : 0 ≤ a) : Nonempty (Aperture p B q a) :=
  ⟨⟨0, by rw [map_zero]; positivity⟩⟩
variable (p) [Fact p.Prime]
theorem one_le_smallWt (v : Slot B) : 1 ≤ smallWt p v :=
  one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
theorem smallWt_le (v : Slot B) : smallWt p v ≤ (p:ℝ)^(s-1) :=
  pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    (Nat.le_pred_of_lt v.idx.isLt)
theorem one_le_carnot (v : Slot B) : 1 ≤ carnot p v :=
  (one_le_smallWt ..).trans (smallWt_le_carnot ..)
public instance : Fintype (Ambient p B q) :=
  Fintype.ofInjective _ (degreeBox (one_le_carnot p) _).injective
public instance : Fintype (Aperture p B q a) :=
  Fintype.ofInjective _ (degreeBox (one_le_smallWt p) _).injective
theorem Ambient.card_le :
    Fintype.card (Ambient p B q) ≤ (4 * d^2 * q * p^(s-1) + 1)^(d^3) := by
  refine le_trans (Fintype.card_le_of_injective _
    (degreeBox (one_le_carnot p) _).injective) ?_
  rw [Fintype.card_fun, Fintype.card_fin,
    ← Nat.cast_ofNat, ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_pow,
    ← Nat.cast_mul, Nat.floor_natCast]
  exact Nat.pow_le_pow_right (Nat.zero_lt_succ _) (Slot.card_le B)
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.PolynomialTranslates
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
namespace NormalForm
open OAI.LinearAlgebra MvPolynomial OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Decoder hiding Slot smallWt carnot
variable {p d s : ℕ} [Fact p.Prime] (B : Shape d s)
variable {σ τ : Type} {w : σ → ℝ}
private theorem aeval_map_C (x : σ → MvPolynomial τ (ZMod p)) (y : W p s (ZMod p)) :
    W.map (aeval x) (W.map C y) = W.map C y := by
  refine W.ext fun j => ?_
  simp
private theorem aeval_const (x : σ → MvPolynomial τ (ZMod p)) (g : Reduct d s p) :
    Unitriangular.map (W.map (aeval (R := ZMod p) x)) (Unitriangular.map (W.map C) g) = Unitriangular.map (W.map C) g :=
  entry_ext fun _ => aeval_map_C ..
private theorem hasDegree_const (g : Reduct d s p) :
    HasDegree w 1 (Unitriangular.map (W.map C) g) := by
  intro r
  rw [entry_map, one_mul]
  exact WDeg.map_C.mono (Nat.cast_nonneg _)
private theorem hasDegree_scaled (g : Reduct d s p)
    {z : W p s (MvPolynomial σ (ZMod p))} (hz : WDeg w 1 z) :
    HasDegree w 1 (Unitriangular.scale z (Unitriangular.map (W.map C) g)) := by
  intro r
  change WDeg _ _ (z ^ r.step * W.map C (entry g r))
  refine ((hz.pow r.step).mul WDeg.map_C).mono ?_
  rw [one_mul, mul_one, add_zero]
private def translate (g : Reduct d s p) : G d (W p s (MvPolynomial (Slot B) (ZMod p))) :=
  N B (Unitriangular.map (W.map C) g * cell (B := B) p X)
private def point (g : Reduct d s p) : Slot B → MvPolynomial (Slot B) (ZMod p) :=
  coords B (translate B g)
private theorem hasDegree_translate (g : Reduct d s p) :
    HasDegree (carnot p) 1 (translate B g) :=
  ((hasDegree_const g).mul (hasDegree_cell (fun _ => Deg.X (by simp)))).normal
private theorem aeval_translate
    (g : Reduct d s p) (x : Slot B → MvPolynomial σ (ZMod p)) :
    Unitriangular.map (W.map (aeval (R := ZMod p) x)) (translate B g) =
      N B (Unitriangular.map (W.map C) g * cell p x) := by
  simp only [translate, map_N, map_mul, aeval_const, map_cell, aeval_X]
private theorem center [NeZero d] (g : Reduct d s p) :
    ∃ θ : W p s (MvPolynomial (Slot B) (ZMod p)),
      WDeg (carnot p) d θ ∧ ∀ y : W p s (ZMod p),
        W.map (aeval (point B (g * central d y))) θ = W.map C y + centerVar p B := by
  refine ⟨entry (translate B g⁻¹) (Root.top d), ?_, ?_⟩
  · simpa only [one_mul, Root.step_top] using hasDegree_translate B g⁻¹ (Root.top d)
  intro y
  rw [← entry_map, aeval_translate, point, translate, cell_coords_N, N_mul_N,
    map_inv, map_mul, map_central, mul_assoc, inv_mul_cancel_left,
    ((isL_cell _).central_mul _).N_eq_self, entry_central_mul, if_pos rfl]
  congr 1
  apply W.ext
  intro j
  have hj : j.val < B.jump (Root.top d) := by rw [B.jump_top]; exact j.isLt
  rw [slot_cell, dif_pos hj]
  rfl
private theorem tri (g : Reduct d s p) (n m : Slot B →₀ ℕ) :
    Finsupp.weight (carnot p) n ≤ Finsupp.weight (carnot p) m →
      (aeval (point B g) (monomial n (1 : ZMod p))).coeff m = if n = m then 1 else 0 := by
  apply option_tri (coords B (N B (Unitriangular.scale (W.teich (X none)) (Unitriangular.map (W.map C) g) *
    cell p (fun v : Slot B => X (some v)))))
  · intro i
    rw [← one_mul (carnot p i)]
    apply HasDegree.onSlot
    apply HasDegree.normal
    apply HasDegree.mul
    · exact hasDegree_scaled g (WDeg.teich (Deg.X le_rfl))
    · exact hasDegree_cell fun _ => Deg.X (by simp)
  · intro v
    simp only [map_coords, map_N, map_mul, Unitriangular.map_scale, W.map_teich, aeval_X,
      Option.elim_none, map_zero, Unitriangular.scale_zero, one_mul,
      map_cell, Option.elim_some, N_cell, coords_cell]
  · intro v
    simp only [map_coords, map_N, map_mul, Unitriangular.map_scale, W.map_teich, aeval_X,
      Option.elim_none, map_one, Unitriangular.scale_one, aeval_const,
      map_cell, Option.elim_some, point, translate]
open Polynomial (eval₂RingHom evalRingHom)
private def run (g : G d (Polynomial (W p s (ZMod p)))) (z : W p s (MvPolynomial σ (ZMod p))) :=
  Unitriangular.map (eval₂RingHom (W.map C) z) g
private theorem run_const (g : G d (Polynomial (W p s (ZMod p)))) (t : W p s (ZMod p)) :
    run g (W.map C t : W p s (MvPolynomial σ (ZMod p))) =
      Unitriangular.map (W.map C) (Unitriangular.map (evalRingHom t) g) :=
  entry_ext fun _ => Polynomial.eval₂_hom ..
private theorem map_run {T : Type} [CommRing T] (f : W p s (MvPolynomial σ (ZMod p)) →+* T)
    (g : G d (Polynomial (W p s (ZMod p)))) (z : W p s (MvPolynomial σ (ZMod p))) :
    Unitriangular.map f (run g z) = Unitriangular.map (eval₂RingHom (f.comp (W.map C)) (f z)) g :=
  entry_ext fun _ => Polynomial.hom_eval₂ ..
private theorem aeval_run (x : σ → MvPolynomial τ (ZMod p))
    (g : G d (Polynomial (W p s (ZMod p)))) (z : W p s (MvPolynomial σ (ZMod p))) :
    Unitriangular.map (W.map (aeval (R := ZMod p) x)) (run g z) = run g (W.map (aeval x) z) := by
  have h : (W.map (aeval (R := ZMod p) x)).comp (W.map C) =
      W.map (p := p) (s := s) C :=
    RingHom.ext (aeval_map_C x)
  rw [map_run, h]
  rfl
private theorem small_run (hw : ∀ i, 0 ≤ w i)
    (g : G d (Polynomial (W p s (ZMod p)))) (x : W p s (MvPolynomial σ (ZMod p)))
    {u : W p s (MvPolynomial σ (ZMod p))} (hu : WLow w 1 u) :
    IsSmall w ((run g x)⁻¹ * run g (x + u)) := by
  have h : (Ideal.Quotient.mk (smallIdeal hw)) u = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hu
  rw [small_iff hw, map_mul, map_inv, map_run, map_run, map_add, h, add_zero, inv_mul_cancel]
variable {B} {g : G d (Polynomial (W p s (ZMod p)))} {D : ℕ}
private theorem degree_run (hg : Horizontal B g D)
    {z : W p s (MvPolynomial σ (ZMod p))} (hz : WDeg w 1 z) : HasDegree w D (run g z) := by
  intro r
  rw [run, entry_map, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
  refine WDeg.sum fun i hi => (WDeg.map_C.mul (hz.pow i)).mono ?_
  rw [zero_add, mul_one]
  exact_mod_cast (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans
    ((hg.deg r).trans (Nat.le_mul_of_pos_right D r.step_pos))
variable [NeZero s]
private theorem hidden_run (hg : Horizontal B g D)
    {x z : W p s (MvPolynomial σ (ZMod p))} (hz : W.base z = W.base x) :
    IsH B ((run g x)⁻¹ * run g z) := by
  intro r
  have hs : W.Starts 1 (z - x) := by rw [W.starts_one_iff, map_sub, hz, sub_self]
  have hd := hg.dvd (W.map C) x (z - x) r
  rw [add_sub_cancel] at hd
  obtain ⟨y, hy⟩ := hd
  rw [run, run, hy]
  simpa only [mul_one] using (hs.pow (B.jump r)).mul_right y
private theorem exists_change (hg : Horizontal B g D) (x : W p s (ZMod p))
    (hw : ∀ i, 0 ≤ w i) {Δ : G d (W p s (MvPolynomial σ (ZMod p)))} (hΔ : IsSmall w Δ)
    {u z : W p s (MvPolynomial σ (ZMod p))} (hu : WLow w 1 u)
    (hz : W.base z = W.base (W.map C x + u)) :
    ∃ change : Slot B → MvPolynomial σ (ZMod p),
      (∀ v, Low w (smallWt p v) (change v)) ∧
      ∀ v, coords B (N B (run g z * Δ)) v =
        aeval change (point B (Unitriangular.map (evalRingHom x) g) v) := by
  let h := (run g (W.map C x + u))⁻¹ * run g z
  have hh : IsH B h := hidden_run hg hz
  let δ := ((run g (W.map C x))⁻¹ * run g (W.map C x + u)) * (h * Δ * h⁻¹)
  have hδ : IsSmall w δ := (small_run hw g _ hu).mul (hΔ.conj hw h)
  have he : run g z * Δ = run g (W.map C x) * δ * h := by
    simp [δ, h, mul_assoc]
  refine ⟨coords B (N B δ), hδ.normal.onSlot, ?_⟩
  intro v
  rw [he, N_mul_right _ hh, run_const, point, map_coords, aeval_translate,
    cell_coords_N, N_mul_N]
public theorem nonempty_orbit (p : ℕ) [Fact p.Prime] [NeZero d] (B : Shape d s) :
    Nonempty (Orbit p B) := by
  refine ⟨⟨point B, tri B, center B, ?_⟩⟩
  intro g D hg t
  let z : W p s (MvPolynomial (Option (Slot B)) (ZMod p)) :=
    W.map C t + W.teich (X none - C (W.base t))
  refine ⟨coords B (N B (run g z * cell p (fun v : Slot B => X (some v)))), ?_, ?_, ?_⟩
  · apply HasDegree.onSlot
    apply HasDegree.normal
    apply HasDegree.mul
    · apply degree_run hg
      exact (WDeg.map_C.mono zero_le_one).add
        (WDeg.teich ((Deg.X le_rfl).sub (Deg.C zero_le_one)))
    · exact hasDegree_cell fun _ => Deg.X <| le_mul_of_one_le_left
        (zero_le_one.trans <| one_le_carnot ..) (by exact_mod_cast hg.pos)
  · intro v
    simp only [z, map_coords, map_N, map_mul, aeval_run, map_add, aeval_map_C, W.map_teich,
      map_sub, map_cell, aeval_X, Option.elim_none, Option.elim_some, aeval_C, algebraMap_eq,
      sub_self, map_zero, add_zero, run_const, point, translate]
  · intro x
    simp only [z, map_coords, map_N, map_mul, aeval_run, map_add, aeval_map_C, W.map_teich,
      map_sub, map_cell, aeval_X, Option.elim_none, Option.elim_some, aeval_C]
    refine exists_change hg x (u := W.teich (X none)) ?_ ?_ ?_ ?_
    · rintro (_ | j)
      · exact zero_le_one
      · exact smallWt_nonneg ..
    · exact isSmall_cell fun _ => Low.X le_rfl
    · exact WLow.teich (Low.X le_rfl)
    · simp
end NormalForm
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.OrbitFrame
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open OAI.NumberTheory.ABC MvPolynomial
variable {p d s : ℕ} {B : Shape d s} [Fact p.Prime] [NeZero d] [NeZero s]
public def Orbit.pointMat (o : Orbit p B) (q : ℕ) (g : Reduct d s p) :
    Matrix (Ambient p B q) (Ambient p B q) (ZMod p) :=
  .of fun u v => (aeval (o.point g) (monomial u.val (1 : ZMod p))).coeff v.val
public def testProj (p : ℕ) (B : Shape d s) (q : ℕ) (a : ℝ) :
    Matrix (Aperture p B q a) (Ambient p B q) (ZMod p) :=
  .of fun b v => if b.val = v.val then 1 else 0
omit [NeZero d] [NeZero s] in
theorem testProj_apply {q : ℕ} {a : ℝ} (ha : a ≤ 1)
    (b : Aperture p B q a) (v : Ambient p B q) :
    testProj p B q a b v = if Aperture.embed ha b = v then 1 else 0 := by
  rw [testProj, Matrix.of_apply]
  exact if_congr (Subtype.coe_inj (a := Aperture.embed ha b)) rfl rfl
public structure FrameData (o : Orbit p B) (q : ℕ) (a : ℝ) where
  nonempty : Nonempty (Aperture p B q a)
  frame : Reduct d s p → Matrix (Ambient p B q) (Aperture p B q a) (ZMod p)
  left_inv (g : Reduct d s p) : testProj p B q a * frame g = 1
  liftAmbient (g : Reduct d s p)
      (P : Matrix (Ambient p B q) (Aperture p B q a) (ZMod p)) :
    ∃ Q : Matrix (Ambient p B q) (Aperture p B q a) (ZMod p), P = o.pointMat q g * Q ∧
      (P = frame g → ∀ v : Ambient p B q,
        a * q * (p : ℝ)^(s-1) < Finsupp.weight (smallWt p) v.val → ∀ b, Q v b = 0)
public def FrameData.packet {o : Orbit p B} {q : ℕ} {a : ℝ}
    (fr : FrameData o q a) : Decoder.Packet (Reduct d s p) p where
  V := Ambient p B q
  B := Aperture p B q a
  inhB := fr.nonempty
  π := testProj p B q a
  F := fr.frame
  left_inv := fr.left_inv
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Dimensions
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open Finsupp
variable {d s q : ℕ} {B : Shape d s} (p : ℕ) [Fact p.Prime] {a : ℝ}
theorem Ambient.pop :
    Fintype.card (Ambient p B q) ≤ (4 * d^2 * q * p^d + 1)^(d^3) := by
  apply (Ambient.card_le _).trans
  have : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  gcongr
  exact (Nat.sub_le ..).trans B.le
private theorem ratio
    {I : Type*} [Fintype I]
    (ha : 0 < a) {C : ℝ} (hC : 1 ≤ C)
    {f : I → (Slot B →₀ ℕ)} (hf : Function.Injective f)
    {r : ℝ} (hd : ∀ i, weight (smallWt p) (f i) ≤ r * (p:ℝ)^(s-1))
    (hcost : r + (d:ℝ)^3 ≤ a * q * C) :
    (Fintype.card I : ℝ) ≤ C^(d^3 : ℕ) * Fintype.card (Aperture p B q a) := by
  apply le_trans (b := C^Fintype.card (Slot B) * Fintype.card (Aperture p B q a)) _ (by
    gcongr
    exact Slot.card_le B)
  refine OAI.NumberTheory.ABC.Decoder.count_ratio (smallWt_nonneg p) hf (by positivity) (zero_lt_one.trans_le hC) ?_
  intro i
  calc
    _ ≤ r * (p:ℝ)^(s-1) + Fintype.card (Slot B) * (p:ℝ)^(s-1) :=
      add_le_add (hd i) (by
        simpa using Finset.sum_le_sum (s := Finset.univ) fun (v : Slot B) _ => smallWt_le p v)
    _ ≤ (a * q * C) * (p:ℝ)^(s-1) := by
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ((add_le_add le_rfl ?_).trans hcost) (by positivity)
      exact_mod_cast Slot.card_le B
    _ = _ := mul_right_comm _ _ _
variable [NeZero d]
theorem Ambient.dim (ha : 0 < a) (ha' : a ≤ 1) (hq : d^3 ≤ q) :
    (Fintype.card (Ambient p B q) : ℝ) ≤
      (8 * (d:ℝ)^2 / a)^(d^3 : ℕ) * Fintype.card (Aperture p B q a) := by
  have h1 : 1 ≤ (d:ℝ)^2 := one_le_pow₀ (by exact_mod_cast NeZero.pos d)
  refine ratio p ha ((le_div_iff₀ ha).2 (by linarith))
    (f := Subtype.val) Subtype.val_injective (r := 4 * (d:ℝ)^2 * q)
    (fun m => (weight_smallWt_le ..).trans m.property) ?_
  calc
    _ ≤ 4 * (d:ℝ)^2 * q + 4 * d^2 * q :=
      add_le_add le_rfl ((show (d:ℝ)^3 ≤ q by exact_mod_cast hq).trans
        (le_mul_of_one_le_left (by positivity) (by linarith)))
    _ = _ := by field_simp; ring
theorem Aperture.grow {σ : ℝ} (ha : 0 < a) (hσ : 0 < σ)
    (hσ' : σ ≤ a / (2 * (d:ℝ)^3)) (hq : (d:ℝ)^3 ≤ σ * q) :
    (Fintype.card (Aperture p B q (a + σ)) : ℝ) ≤
      (1 + 4 * (d:ℝ)^3 * σ / a) * Fintype.card (Aperture p B q a) := by
  have hs : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  rw [le_div_iff₀ (by positivity)] at hσ'
  have h1 : 1 ≤ 1 + 2 * σ / a := le_add_of_nonneg_right (by positivity)
  have hcost : (a + σ) * q + (d:ℝ)^3 ≤ a * q * (1 + 2 * σ / a) := by
    exact (add_le_add le_rfl hq).trans_eq (by field_simp; ring)
  refine (ratio p ha h1 (f := Subtype.val) Subtype.val_injective
    (fun (m : Aperture p B q (a + σ)) => m.property) hcost).trans ?_
  refine mul_le_mul_of_nonneg_right
    ((OAI.NumberTheory.ABC.Decoder.pow_small (by positivity) ?_).trans_eq ?_) (by positivity)
  · push_cast
    rwa [← mul_div_assoc, div_le_one ha, ← mul_assoc,
      mul_comm _ σ, mul_comm _ 2]
  · push_cast
    ring
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Frames
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Orbit
open MvPolynomial
variable {p d s : ℕ} {B : Shape d s} [Fact p.Prime] [NeZero d] [NeZero s] (o : Orbit p B)
  (q : ℕ) (a : ℝ) (g : Reduct d s p)
public def gen (m : Slot B →₀ ℕ) (v : Ambient p B q) : ZMod p :=
  (aeval (o.point g) (monomial v.val (1 : ZMod p))).coeff m
public def packetSpan : Submodule (ZMod p) (Ambient p B q → ZMod p) :=
  Submodule.span _ (Set.range fun b : Aperture p B q a => o.gen q g b.val)
theorem finrank_packetSpan_le :
    Module.finrank (ZMod p) (o.packetSpan q a g) ≤ Fintype.card (Aperture p B q a) :=
  finrank_range_le_card (R := ZMod p) _
theorem gen_mem (m : Slot B →₀ ℕ)
    (hm : Finsupp.weight (smallWt p) m ≤ a * q * (p : ℝ)^(s-1)) :
    o.gen q g m ∈ o.packetSpan q a g :=
  Submodule.subset_span ⟨⟨m, hm⟩, rfl⟩
theorem packetSpan_mono {a a' : ℝ} (ha : a ≤ a') :
    o.packetSpan q a g ≤ o.packetSpan q a' g := by
  apply Submodule.span_le.mpr
  rintro _ ⟨b, rfl⟩
  exact o.gen_mem _ _ _ _ (b.property.trans (by gcongr))
theorem frame_col_mem (fr : FrameData o q a) (b : Aperture p B q a) :
    (fr.frame g).col b ∈ o.packetSpan q a g := by
  obtain ⟨Q, hQ, hz⟩ := fr.liftAmbient g (fr.frame g)
  have : (fr.frame g).col b = ∑ v, Q v b • o.gen q g v.val := by
    funext u
    rw [hQ, Matrix.col_apply, Matrix.mul_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun v _ => mul_comm ((o.pointMat q g) u v) _
  rw [this]
  refine Submodule.sum_mem _ fun v _ => ?_
  by_cases h : Finsupp.weight (smallWt p) v.val ≤ a * q * (p : ℝ)^(s-1)
  · exact Submodule.smul_mem _ _ (o.gen_mem q a g v.val h)
  · rw [hz rfl v (lt_of_not_ge h) b, zero_smul]
    exact Submodule.zero_mem _
private theorem triangular :
    Matrix.BlockUnitriangular (o.pointMat q g)
      (fun v => OrderDual.toDual (Finsupp.weight (carnot p) v.val)) := by
  intro u v h
  have huv : Finsupp.weight (carnot p) u.val ≤ Finsupp.weight (carnot p) v.val :=
    le_of_not_gt h
  rw [pointMat, Matrix.of_apply, o.tri g _ _ huv, Matrix.one_apply]
  exact if_congr Subtype.coe_inj rfl rfl
open Matrix
private theorem compressed_mul_inv (ha : a ≤ 1) :
    let C := testProj p B q a * o.pointMat q g * (testProj p B q a)ᵀ
    C * C⁻¹ = 1 := by
  intro C
  have e : C = (o.pointMat q g).submatrix (Aperture.embed ha) (Aperture.embed ha) := by
    ext
    simp [C, mul_apply, testProj_apply ha]
  rw [e]
  exact ((triangular o q g).submatrix (Aperture.embed ha).injective).mul_inv
theorem exists_frameData (ha₀ : 0 ≤ a) (ha : a ≤ 1) : Nonempty (FrameData o q a) := by
  let M := o.pointMat q
  let S := testProj p B q a
  let C (g : Reduct d s p) := S * M g * Sᵀ
  let L (g : Reduct d s p) := Sᵀ * (C g)⁻¹
  refine ⟨{
    nonempty := Aperture.nonempty ha₀
    frame g := M g * L g
    left_inv := ?_
    liftAmbient := ?_
  }⟩
  · intro g
    rw [← Matrix.mul_assoc]
    unfold L
    rw [← Matrix.mul_assoc]
    exact compressed_mul_inv o q a g ha
  · intro g P
    by_cases h : P = M g * L g
    · refine ⟨L g, h, ?_⟩
      intro _ v hv b
      have z (i : Aperture p B q a) : Sᵀ v i = 0 := by
        have : i.val ≠ v.val := by
          intro e
          rw [← e] at hv
          exact hv.not_ge i.property
        simp only [S, transpose_apply, testProj, of_apply, if_neg this]
      simp only [L, mul_apply, z, zero_mul, Finset.sum_const_zero]
    · refine ⟨(o.pointMat q g)⁻¹ * P, ?_, fun he => (h he).elim⟩
      rw [← Matrix.mul_assoc, (triangular o q g).mul_inv, Matrix.one_mul]
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Orbit
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Interpolation
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Orbit
open OAI.NumberTheory.ABC MvPolynomial Witt
open OAI.LinearAlgebra
open OAI.NumberTheory.ABC.Decoder (G weight_option option_degree_coarse)
variable {p d s : ℕ} {B : Shape d s} [Fact p.Prime] [NeZero d] [NeZero s] (o : Orbit p B)
private theorem change_mem (q : ℕ) (a : ℝ) (g : Reduct d s p)
    (change : Slot B → MvPolynomial (Option (Slot B)) (ZMod p))
    (hc : ∀ v, Low (fun i => Option.elim i 1 (smallWt p)) (smallWt p v) (change v))
    (m : Option (Slot B) →₀ ℕ)
    (hm : Finsupp.weight (fun i => Option.elim i 1 (smallWt p)) m ≤
      a * q * (p : ℝ)^(s-1)) :
    (fun v : Ambient p B q =>
      (aeval change (aeval (o.point g) (monomial v.val (1 : ZMod p)))).coeff m)
      ∈ o.packetSpan q a g := by
  refine Decoder.Orbit.combine_mem (fun v : Ambient p B q =>
    aeval (o.point g) (monomial v.val (1 : ZMod p)))
    ((lcoeff (ZMod p) m).comp (aeval change).toLinearMap) (o.packetSpan q a g) ?_
  intro n hn
  have low : Low (smallWt p) (Finsupp.weight (smallWt p) n)
      (monomial n (1 : ZMod p)) := Low.monomial le_rfl
  exact o.gen_mem q a g n (((low.aeval hc) m (mem_support_iff.mpr hn)).trans hm)
variable (q : ℕ) (a σ : ℝ) (g : G d (Polynomial (OAI.NumberTheory.ABC.Witt.W p s (ZMod p))))
  (D : ℕ) (t : OAI.NumberTheory.ABC.Witt.W p s (ZMod p))
private def Interpolates (z : Ambient p B q → ZMod p) : Prop :=
  ∃ w : Ambient p B q → Polynomial (ZMod p),
    (∀ v, (w v).natDegree ≤ D * (4 * d^2 * q)) ∧
    (∀ v, (w v).eval (W.base t) = z v) ∧
    ∀ (x : OAI.NumberTheory.ABC.Witt.W p s (ZMod p)) (h : ℕ), (h : ℝ) + 1 ≤ σ * q →
      (fun v => (Polynomial.taylor (W.base x) (w v)).coeff h)
      ∈ o.packetSpan q (a + σ) (Unitriangular.map (Polynomial.evalRingHom x) g)
private theorem gen_interpolates (hg : Horizontal B g D) (m : Aperture p B q a) :
    o.Interpolates q a σ g D t (o.gen q (Unitriangular.map (Polynomial.evalRingHom t) g) m.val) := by
  obtain ⟨path, hd, ht, hx⟩ := o.curve g D hg t
  let M (v : Ambient p B q) := monomial v.val (1 : ZMod p)
  let f (v : Ambient p B q) : Polynomial (ZMod p) :=
    (optionEquivRight _ _ (aeval path (M v))).coeff m.val
  have hP : 0 < p^(s-1) := pow_pos (Fact.out : p.Prime).pos _
  refine ⟨fun v => Decoder.Cartier.lower (p^(s-1)) (W.base t) (f v), ?_, ?_, ?_⟩
  · intro v
    apply Decoder.Cartier.natDegree_lower_le hP
    have hMv : Deg (carnot p) ((4*d^2*q*p^(s-1) : ℕ) : ℝ) (M v) := by
      push_cast
      exact Deg.monomial v.property
    refine option_degree_coarse (fun i => zero_le_one.trans (one_le_carnot p i)) ?_ _
    exact ((hMv.scaled (Nat.cast_nonneg D)).aeval hd).mono (by push_cast; exact le_of_eq (by ring))
  · intro v
    obtain ⟨t0, ht0⟩ := ZMod.intCast_surjective (W.base t)
    rw [← ht0, Decoder.Cartier.eval_lower, ht0]
    unfold f
    rw [Decoder.optionEquivRight_eval_coeff, ← AlgHom.comp_apply, comp_aeval,
      show (fun v => aeval (fun j => Option.elim j (C (W.base t)) X) (path v)) = _
        from funext ht]
    rfl
  · intro x h hh
    obtain ⟨x0, hx0⟩ := ZMod.intCast_surjective (W.base x)
    rw [← hx0]
    apply Decoder.Cartier.taylor_coeff_lower_mem
    intro e0 hd
    rw [hx0]
    obtain ⟨change, hc, he⟩ := hx x
    simp only [f, Decoder.optionEquivRight_taylor_coeff, Decoder.optionEquivRight_coeff_coeff]
    have he' (u : MvPolynomial (Slot B) (ZMod p)) :
        aeval (fun j => Option.elim j (C (W.base x) + X none) (fun v => X (some v)))
            (aeval path u) =
          aeval change (aeval (o.point (Unitriangular.map (Polynomial.evalRingHom x) g)) u) := by
      simp only [← AlgHom.comp_apply, comp_aeval, he]
    simp only [he']
    refine o.change_mem q _ _ change hc _ ?_
    rw [weight_option, add_mul, add_mul, add_comm (_ * _ * _)]
    apply add_le_add _ m.property
    calc
      (e0 : ℝ) ≤ ((h : ℝ) + 1) * (p : ℝ)^(s-1) := by exact_mod_cast hd.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hh (by positivity)
public theorem packetSpan_interpolate (hg : Horizontal B g D) (z : Ambient p B q → ZMod p)
    (hz : z ∈ o.packetSpan q a (Unitriangular.map (Polynomial.evalRingHom t) g)) :
    ∃ w : Ambient p B q → Polynomial (ZMod p),
      (∀ v, (w v).natDegree ≤ D * (4 * d^2 * q)) ∧
      (∀ v, (w v).eval (W.base t) = z v) ∧
      ∀ (x : OAI.NumberTheory.ABC.Witt.W p s (ZMod p)) (h : ℕ), (h : ℝ) + 1 ≤ σ * q →
        (fun v => (Polynomial.taylor (W.base x) (w v)).coeff h)
        ∈ o.packetSpan q (a + σ) (Unitriangular.map (Polynomial.evalRingHom x) g) := by
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨m, rfl⟩ := hy
    exact o.gen_interpolates q a σ g D t hg m
  | zero =>
    refine ⟨fun _ => 0, by simp, by simp, fun x h _ => ?_⟩
    simp only [map_zero, Polynomial.coeff_zero]
    exact Submodule.zero_mem _
  | add y y' _ _ ih ih' =>
    obtain ⟨w, hd, he, hw⟩ := ih
    obtain ⟨w', hd', he', hw'⟩ := ih'
    refine ⟨fun v => w v + w' v, fun v => ?_, by simp [he, he'], fun x h hh => ?_⟩
    · exact (Polynomial.natDegree_add_le _ _).trans (max_le (hd v) (hd' v))
    · simp only [map_add, Polynomial.coeff_add]
      exact Submodule.add_mem _ (hw x h hh) (hw' x h hh)
  | smul r y _ ih =>
    obtain ⟨w, hd, he, hw⟩ := ih
    refine ⟨fun v => r • w v, fun v => ?_, by simp [Polynomial.eval_smul, he], fun x h hh => ?_⟩
    · exact (Polynomial.natDegree_smul_le _ _).trans (hd v)
    · simp only [map_smul, Polynomial.coeff_smul]
      exact Submodule.smul_mem _ r (hw x h hh)
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Orbit
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Realization
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
public theorem frame_realize {d s p : ℕ} [Fact p.Prime] [NeZero d] [NeZero s]
    {B : Shape d s} (o : Orbit p B) (q : ℕ) (a : ℝ) (hq : d^3 ≤ q)
    (ha : 0 < a) (ha' : a ≤ 1/4) :
    ∃ fr : FrameData o q a, Supports B fr.packet a q := by
  have ha1 : a ≤ 1 := ha'.trans (by norm_num)
  obtain ⟨fr⟩ := o.exists_frameData q a ha.le ha1
  refine ⟨fr, {
    dim := Ambient.dim p ha ha1 hq
    pop := Ambient.pop p
    curve := ?_
  }⟩
  intro σ hσ hσ' hq'
  refine ⟨o.packetSpan q (a + σ), ?_, ?_, ?_⟩
  · intro g
    change LinearMap.range (fr.frame g).mulVecLin ≤ _
    rw [Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨b, rfl⟩
    exact o.packetSpan_mono q g (le_add_of_nonneg_right hσ.le)
      (o.frame_col_mem q a g fr b)
  · intro g
    exact (Nat.cast_le.mpr (o.finrank_packetSpan_le q (a + σ) g)).trans
      (Aperture.grow p ha hσ hσ' hq')
  · intro g D hg t b
    exact o.packetSpan_interpolate q a σ g D t hg _ (o.frame_col_mem q a _ fr b)
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.ProbeIdentities
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open OAI.NumberTheory.ABC.Decoder (inflate testMonomial joint inBlocks inflate_correct)
open OAI.NumberTheory.ABC.Decoder
  (weight_eq_sum_curry curry_joinAddEquiv joinAddEquiv_curry weight_joinAddEquiv)
open OAI.NumberTheory.ABC Witt Finsupp MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Kronecker
variable {d s p q n : ℕ} {B : Shape d s} {a : ℝ}
public def channelWt (p : ℕ) (i : Fin n) (x : Fin n × Slot B) : ℝ :=
  if x.1 = i then carnot p x.2 else 0
theorem weight_channelWt (i : Fin n) (m : (Fin n × Slot B) →₀ ℕ) :
    weight (channelWt p i) m = weight (carnot p) (m.curry i) := by
  rw [weight_eq_sum_curry, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [channelWt]
  · intro j _ hj
    simp [channelWt, hj, weight_apply]
private theorem test_deg (ha : a ≤ 1) (b : Fin n → Aperture p B q a) (i : Fin n) :
    Deg (channelWt p i) ((d : ℝ)^2 * q * (p : ℝ)^(s-1))
      (testMonomial (k := ZMod p) Subtype.val (Aperture.embed ha) b) := by
  apply Deg.monomial
  rw [weight_channelWt, joint, curry_joinAddEquiv]
  exact (b i).carnot_le ha
private theorem support_tested (ha : a ≤ 1) (b : Fin n → Aperture p B q a)
    {f : MvPolynomial (Fin n × Slot B) (ZMod p)}
    (hf : ∀ i, Deg (channelWt p i) ((d : ℝ)^2 * q * (p : ℝ)^(s-1)) f) :
    ∀ m ∈ (testMonomial Subtype.val (Aperture.embed ha) b * f).support,
      m ∈ Set.range (joint (Subtype.val : Ambient p B q → _)) := by
  intro m hm
  refine ⟨fun i => ⟨m.curry i, ?_⟩, joinAddEquiv_curry _⟩
  rw [← weight_channelWt i m]
  refine ((test_deg ha b i).mul (hf i) m hm).trans ?_
  rw [← two_mul, ← mul_assoc, ← mul_assoc]
  gcongr
  norm_num
private theorem joint_budget (ha : 0 ≤ a) {β : ℝ}
    (J : Finset (Fin n)) (hJ : (J.card : ℝ) ≤ β * n)
    (v : Fin n → Ambient p B q)
    (hv : ∀ j ∉ J, weight (smallWt p) (v j).val ≤ a * q * (p : ℝ)^(s-1)) :
    weight (fun x => smallWt p x.2) (joint Subtype.val v) ≤
      (a + β * (4 * (d : ℝ)^2)) * n * q * (p : ℝ)^(s-1) := by
  let aperture := a * q * (p : ℝ)^(s-1)
  let cutoff := 4 * (d : ℝ)^2 * q * (p : ℝ)^(s-1)
  have ha' : 0 ≤ aperture := by dsimp [aperture]; positivity
  rw [joint, weight_joinAddEquiv]
  calc
    _ ≤ ∑ j, (aperture + if j ∈ J then cutoff else 0) := by
      refine Finset.sum_le_sum fun j _ => ?_
      split
      · exact (weight_smallWt_le p (v j).val).trans
          ((v j).property.trans (le_add_of_nonneg_left ha'))
      · rw [add_zero]
        exact hv j ‹_›
    _ = n * aperture + J.card * cutoff := by
      simp [Finset.sum_add_distrib]
    _ ≤ n * aperture + β * n * cutoff := by
      have : 0 ≤ cutoff := by dsimp [cutoff]; positivity
      gcongr
    _ = _ := by dsimp [aperture, cutoff]; ring
variable [Fact p.Prime] [NeZero d] [NeZero s] {o : Orbit p B}
variable {Row Col : Type*} [Fintype Row] {β radius : ℝ}
public def Residual (q : ℕ) (o : Orbit p B) (g : Fin n → Reduct d s p) (radius : ℝ)
    (f : MvPolynomial (Fin n × Slot B) (ZMod p)) : Prop :=
  (∀ i, Deg (channelWt p i) ((d : ℝ)^2 * q * (p : ℝ)^(s-1)) f) ∧
  High (fun x => smallWt p x.2) radius
    (inBlocks (fun j => o.point (g j)) f)
theorem readJets (fr : FrameData o q a) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hr : (a + β * (4 * (d : ℝ)^2)) * n * q * (p : ℝ)^(s-1) ≤ radius)
    (g : Fin n → Reduct d s p)
    (F : Matrix Col Row (MvPolynomial (Fin n × Slot B) (ZMod p)))
    (S : Matrix Row Col (ZMod p)) (target : Matrix Col Col (ZMod p))
    (P : Fin n → Matrix (Ambient p B q) (Aperture p B q a) (ZMod p))
    (J : Finset (Fin n)) (hJ : (J.card : ℝ) ≤ β * n)
    (hP : ∀ j ∉ J, P j = fr.frame (g j))
    (h : ∀ e0 e0', Residual q o g radius
      ((F * S.map (C (σ := Fin n × Slot B))) e0 e0' - C (target e0 e0'))) :
    inflate Subtype.val (Aperture.embed (p := p) (B := B) (q := q) ha') F * (piKronecker P ⊗ₖ S) =
      piKronecker (fun j => testProj p B q a * P j) ⊗ₖ target := by
  choose Q hQ hgood using fun j => fr.liftAmbient (g j) (P j)
  refine inflate_correct Subtype.val_injective _ _ (testProj_apply ha')
    (fun j => o.point (g j)) F S target P Q ?_ ?_
  · exact hQ
  intro b e0 e0'
  refine ⟨support_tested ha' b (h e0 e0').1, ?_⟩
  intro v c nz
  rw [piKronecker_apply, Finset.prod_ne_zero_iff] at nz
  rw [map_mul]
  apply ((h e0 e0').2.mul_left (fun x => smallWt_nonneg ..)).coeff_eq_zero
  refine (joint_budget ha J hJ v ?_).trans hr
  intro j hj
  exact le_of_not_gt fun hx =>
    nz j (Finset.mem_univ j) (hgood j (hP j hj) (v j) hx (c j))
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Polarization
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open OAI.NumberTheory.ABC.Decoder (central inBlocks inBlocks_rename)
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Polar
variable {d n p s q : ℕ} {B : Shape d s} [Fact p.Prime]
private def combine (θ : Fin n → (W p s (MvPolynomial (Slot B) (ZMod p)))) (i : Fin n) : W p s (MvPolynomial (Fin n × Slot B) (ZMod p)) :=
  W.map (rename (Prod.mk i)) (θ i)
private theorem combine_deg (θ : Fin n → (W p s (MvPolynomial (Slot B) (ZMod p)))) (hθ : ∀ i, WDeg (carnot p) d (θ i))
    (f : WP (Fin n) s (ZMod p)) (i : Fin n) {e0 : ℝ}
    (hf : Deg (fun x => if x.1 = i then wt p x else 0) e0 f) :
    Deg (channelWt p i) (d * e0) (waeval (combine θ) f) := by
  refine (hf.scaled (Nat.cast_nonneg d)).aeval ?_
  rintro ⟨j, r⟩
  simp only [combine, W.slot_map, Pi.smul_apply, smul_eq_mul]
  split
  next h =>
    subst i
    exact (hθ j r).rename (by simp [channelWt])
  next h =>
    have hx := (hθ j r).scaled (show (0 : ℝ) ≤ 0 from le_rfl)
    rw [zero_mul] at hx
    rw [mul_zero]
    exact hx.rename (by simp [channelWt, h])
private theorem combine_subst (θ : Fin n → (W p s (MvPolynomial (Slot B) (ZMod p))))
    (c : Fin n → Slot B → MvPolynomial (Slot B) (ZMod p)) (i : Fin n) :
    W.map (inBlocks c) (combine θ i) =
      combine (fun j => W.map (aeval (c j)) (θ j)) i := by
  apply W.ext; intro r
  simp only [combine, W.slot_map, inBlocks_rename]
variable [NeZero d] [NeZero s]
private theorem combine_high (o : Orbit p B) (g : Fin n → Reduct d s p)
    (θ : Fin n → (W p s (MvPolynomial (Slot B) (ZMod p)))) (y : Fin n → W p s (ZMod p))
    (hθ : ∀ i, W.map (aeval (o.point (g i))) (θ i) = W.map C (y i) + centerVar p B)
    (f : WP (Fin n) s (ZMod p)) {r : ℝ}
    (hf : Jet y r f 0) :
    High (fun x => smallWt p x.2) r
      (inBlocks (fun i => o.point (g i)) (waeval (combine θ) f)) := by
  let center := combine (fun _ : Fin n => centerVar p B)
  have eq : inBlocks (fun i => o.point (g i)) (waeval (combine θ) f) =
      waeval center (shift y f) := by
    rw [algHom_waeval, waeval_shift]
    apply waeval_congr
    intro i
    rw [combine_subst]
    simp only [center, combine, hθ, map_add]
    congr 1
    apply W.ext; intro j
    simp only [W.slot_map, rename_C, MvPolynomial.algebraMap_eq]
  rw [eq]
  rw [Jet, sub_zero] at hf
  refine hf.aeval ?_
  rintro ⟨i, j⟩
  simp only [center, combine, W.slot_map, centerVar, rename_X]
  exact Low.X le_rfl
variable {σ : Type} [Fintype σ] {D : ℝ}
theorem exists_transfer
    (o : Orbit p B) (mask : Fin n → Reduct d s p)
    (A : Fin n → σ → ℤ) (pol : Polarization A p s D (s * q * (p : ℝ)^(s-1))) :
    ∃ T : WP σ s (ZMod p) →ₗ[ZMod p] (MvPolynomial (Fin n × Slot B) (ZMod p)), T 1 = 1 ∧
      ∀ (z : σ → W p s (ZMod p)) (r : ℝ) (f),
        Deg (wt p) D f →
        Jet z r f 0 →
        Residual q o
          (fun i => mask i * central d (∑ x, (A i x : W p s (ZMod p)) * z x)) r (T f) := by
  choose θ hdeg hcenter using fun i => o.center (mask i)
  refine ⟨(waeval (combine θ)).toLinearMap.comp pol.T, by simp [pol.one], ?_⟩
  intro z r f hD hf
  change Residual _ _ _ _ (waeval (combine θ) (pol.T f))
  constructor
  · intro i
    refine (combine_deg θ hdeg (pol.T f) i (pol.deg f i)).mono ?_
    rw [← mul_assoc, ← mul_assoc, pow_two]
    gcongr
    exact B.le
  · refine combine_high _ _ θ (fun i => ∑ x, (A i x : W p s (ZMod p)) * z x)
      (fun i => hcenter i _) _ ?_
    simpa using (pol.jet hD Deg.zero hf)
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Decoding
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open OAI.NumberTheory.ABC (HasCert)
open OAI.NumberTheory.ABC.Decoder (central HasDecode inflate)
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Polar OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Kronecker
variable {Row Col : Type} [Fintype Row]
variable {d s p n q : ℕ} {B : Shape d s} [NeZero d] [NeZero s] [Fact p.Prime]
variable {σ L Alt : Type} [Fintype σ] [DecidableEq Col]
variable {A : Fin n → σ → ℤ} {z : L → σ → W p s (ZMod p)}
  {S : L → Alt → Matrix Row Col (ZMod p)} {first : Alt}
  {D degree radius β a : ℝ}
private def Reads (q : ℕ) (o : Orbit p B) (g : Fin n → Reduct d s p) (radius : ℝ)
    (F : Matrix Col Row (MvPolynomial (Fin n × Slot B) (ZMod p))) (U : Matrix Row Col (ZMod p)) (Y : Matrix Col Col (ZMod p)) : Prop :=
  ∀ e0 e, Residual q o g radius
    ((F * U.map (C (σ := Fin n × Slot B))) e0 e - C (Y e0 e))
private def centers (A : Fin n → σ → ℤ) (z : L → σ → W p s (ZMod p))
    (mask : Fin n → Reduct d s p) (i : L) (j : Fin n) : Reduct d s p :=
  mask j * central d (∑ x, (A j x : W p s (ZMod p)) * z i x)
private theorem reads_certificate
    (pol : Polarization A p s D ((s : ℝ) * q * (p : ℝ) ^ (s-1)))
    (hD : 0 ≤ D) (hd : degree ≤ D) (target : L)
    (hcert : HasCert z S first target degree radius)
    (o : Orbit p B) (mask : Fin n → Reduct d s p) :
    ∃ F : Matrix Col Row (MvPolynomial (Fin n × Slot B) (ZMod p)),
      (∀ i alt, Reads q o (centers A z mask i) radius F (S i first - S i alt) 0) ∧
      Reads q o (centers A z mask target) radius F (S target first) 1 := by
  obtain ⟨T, hT, ht⟩ := exists_transfer o mask A pol
  obtain ⟨F, hdeg, hdiff, hid⟩ := hcert
  have hdeg' := fun e0 r => (hdeg e0 r).mono hd
  refine ⟨F.map T, ?_, ?_⟩
  · intro i alt e0 e
    rw [← OAI.NumberTheory.ABC.Decoder.transfer_entry hT]
    refine ht (z i) _ _ (OAI.NumberTheory.ABC.Decoder.deg_entry hD F hdeg' _ _ _ _) ?_
    rw [Matrix.zero_apply, map_zero, sub_zero, OAI.NumberTheory.ABC.Decoder.sub_probe, Matrix.sub_apply,
      Jet, sub_zero]
    exact hdiff i alt e0 e
  · intro e0 e
    rw [← OAI.NumberTheory.ABC.Decoder.transfer_entry hT]
    refine ht (z target) _ _ (OAI.NumberTheory.ABC.Decoder.deg_entry hD F hdeg' _ _ _ _) ?_
    simpa only [Jet, sub_zero, Matrix.one_apply, apply_ite C, map_zero, map_one] using hid e0 e
variable {o : Orbit p B}
private theorem hasDecode_frame
    (fr : FrameData o q a) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (pol : Polarization A p s D ((s : ℝ) * q * (p : ℝ) ^ (s-1)))
    (hcert : ∀ target, HasCert z S first target degree radius)
    (hD : 0 ≤ D) (hd : degree ≤ D)
    (hr : (a + β * (4 * (d : ℝ)^2)) * n * q * (p : ℝ) ^ (s-1) ≤ radius) :
    HasDecode β S first (testProj p B q a)
      (fun i j mask => fr.frame (mask * central d (∑ x, (A j x : W p s (ZMod p)) * z i x))) := by
  intro target mask
  obtain ⟨F, hdiff, hid⟩ := reads_certificate pol hD hd target (hcert target) o mask
  refine ⟨inflate Subtype.val (Aperture.embed ha') F, ?_⟩
  intro i P J hJ hP
  constructor
  · intro alt
    rw [readJets fr ha ha' hr (centers A z mask i) F _ 0 P J hJ hP (hdiff i alt)]
    simp
  · rintro rfl
    exact readJets fr ha ha' hr _ F _ _ P J hJ hP hid
theorem FrameData.robust
    (fr : FrameData o q a) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Robust fr.packet a q := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pol hcert hD hd _ hr
  exact hasDecode_frame fr ha ha' pol hcert hD hd hr
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Existence
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open Filter
public theorem robustPacketExistence : RobustPacketExistence := by
  intro d s _ _ B _ a ha ha'
  filter_upwards [eventually_ge_atTop (d^3)] with q hq
  have h (p : ℕ) [Fact p.Prime] :
      ∃ P : OAI.NumberTheory.ABC.Decoder.Packet (Reduct d s p) p, Supports B P a q ∧ Robust P a q := by
    obtain ⟨o⟩ := NormalForm.nonempty_orbit p B
    obtain ⟨fr, hfr⟩ := frame_realize o q a hq ha ha'
    exact ⟨_, hfr, fr.robust ha.le (ha'.trans (by norm_num))⟩
  exact ⟨fun p _ => (h p).choose, fun p _ => (h p).choose_spec.1, fun p _ => (h p).choose_spec.2⟩
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end


theorem OMA.solution : OMA.R_Erdos208_erdos_208_parts_i_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.robustPacketExistence
