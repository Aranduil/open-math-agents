import OMAReductions.R_Erdos208_erdos_208_parts_i_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ConstantJet
section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
open MvPolynomial NumberField
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
public def Encoded (s r : ℕ) {L : Type} [Field L] [NumberField L] (y : 𝓞 L)
    (J cost : ℝ) : Prop :=
  ∃ D ≥ s, ∃ H : ℝ, 1 + D ≤ H ∧ D * H ≤ cost ∧
    ∃ f : MvPolynomial (Fin r) ℤ, f.totalDegree ≤ D ∧ ‖f‖ ≤ Real.exp (J + cost) ∧
      ∃ a : Fin r → L,
        (∀ i, ∃ b c : 𝓞 L, c ≠ 0 ∧ a i * (c : L) = b ∧
          ∀ v : InfinitePlace L, v (b : L) ≤ Real.exp H ∧ v (c : L) ≤ Real.exp H) ∧
        ∀ α : Fin r →₀ ℕ, α.degree < s →
          eval₂Hom (Int.castRingHom L) a (hasse α f) = if α = 0 then (y : L) else 0
public def ConstantJetBound : Prop :=
  ∀ s : ℕ, 2 ≤ s →
    ∃ r : ℕ, 0 < r ∧ ∃ C : ℝ, 1 ≤ C ∧
      ∀ (y : 𝓞 ℚ) (J : ℝ), 0 ≤ J →
        (∀ v : InfinitePlace ℚ, v (y : ℚ) ≤ Real.exp J) →
        Encoded s r y J C
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Basic
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
open OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Witt Filter NumberField OAI.LinearAlgebra OAI.NumberTheory.Transcendence.MatrixApprox
open OAI.NumberTheory.ABC.Transport (EvenFibers discrepancy)
variable {d s : ℕ} {ι κ : Type}
public abbrev Family (d s : ℕ) := ∀ (p : ℕ) [Fact p.Prime], Packet (G d (W p s (ZMod p))) p
public def Leaks [Fintype ι] {p : ℕ} [Fact p.Prime] {V : Type} (P : Packet V p)
    (x y : ι → V) (M : Matrix ι ι (ZMod p)) (ℓ : ℝ) : Prop :=
  LowRank (ℓ * Fintype.card ι * Fintype.card P.B)
    (discrepancy (P.F ∘ x) (P.F ∘ y) M)
variable (K : Type) [Field K] [NumberField K]
public def RowCost [Fintype κ] (M : Matrix ι κ (𝓞 K)) (h : ℝ) : Prop :=
  ∀ (v : InfinitePlace K) (i : ι), ∑ j, v (M i j) ≤ Real.exp h
variable [NeZero s] {R : Type} [CommRing R] [Algebra (𝓞 K) R]
variable [Fintype ι] [Fintype κ]
public abbrev residue {p : ℕ} [Fact p.Prime] (φ : R →+* W p s (ZMod p)) :=
  (W.base.comp φ).comp (algebraMap (𝓞 K) R)
public structure Good (P : Family d s) (x y : ι → G d R)
    (M : Matrix ι ι (𝓞 K)) (h ℓ : ℝ) : Prop where
  det_ne [DecidableEq ι] : M.det ≠ 0
  row : RowCost K M h
  leaks : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : R →+* W p s (ZMod p))
    (g : G d (W p s (ZMod p))),
    Leaks (P p) (fun i => g * Unitriangular.map φ (x i)) (fun i => g * Unitriangular.map φ (y i))
      (M.map (residue K φ)) ℓ
public def Trip (P : Family d s) (x y : ι → G d R) (h ℓ : ℝ) : Prop :=
  ∃ M, Good K P x y M h ℓ
public structure Ride (P : Family d s) (x y : ι → G d R) (h ℓ : ℝ) : Prop where
  forward : Trip K P x y h ℓ
  backward : Trip K P y x h ℓ
public structure Shuttle (P : Family d s) (x : ι → G d R) (y : κ → G d R) (h ℓ : ℝ) (D : ℕ) : Prop where
  pos : 0 < D
  left : Fintype.card ι ∣ D
  right : Fintype.card κ ∣ D
  ride {τ : Type} [Fintype τ] {f : τ → ι} {g : τ → κ} :
    D ∣ Fintype.card τ → EvenFibers f → EvenFibers g →
      Ride K P (x ∘ f) (y ∘ g) h ℓ
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Transport
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open Polynomial OAI.LinearAlgebra OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Decoder
public structure Shape (d s : ℕ) where
  wt : Fin (d+1) → Fin (s+1)
  mono : Monotone wt
  onto : Function.Surjective wt
variable {d s : ℕ}
public def Shape.jump (S : Shape d s) (r : Root d) : ℕ :=
  (S.wt r.j).val - (S.wt r.i).val
public structure Horizontal {R : Type} [CommRing R] (S : Shape d s)
    (g : G d (Polynomial R)) (D : ℕ) : Prop where
  pos : 0 < D
  deg (r : Root d) : (entry g r).natDegree ≤ D
  dvd {A : Type} [CommRing A] (f : R →+* A) (x z : A) (r : Root d) :
    z ^ S.jump r ∣
      entry ((Unitriangular.map (eval₂RingHom f x) g)⁻¹ * Unitriangular.map (eval₂RingHom f (x+z)) g) r
public abbrev Reduct (d s p : ℕ) [Fact p.Prime] :=
  G d (W p s (ZMod p))
public abbrev Families (d s : ℕ) :=
  ∀ (p : ℕ) [Fact p.Prime], Packet (Reduct d s p) p
public def Families.onInt (P : Families d s) : PacketSys (G d ℤ) :=
  fun p _ => { P p with
    F := fun g => (P p).F (Unitriangular.map (Int.castRingHom _) g)
    left_inv := fun _ => (P p).left_inv _ }
variable [NeZero s]
public structure Supports {p : ℕ} [Fact p.Prime] (S : Shape d s)
    (P : Packet (Reduct d s p) p) (a : ℝ) (q : ℕ) : Prop where
  dim : (Fintype.card P.V : ℝ) ≤ (8 * (d : ℝ)^2 / a)^(d^3 : ℕ) * Fintype.card P.B
  pop : Fintype.card P.V ≤ (4 * d^2 * q * p^d + 1)^(d^3)
  curve : ∀ (σ : ℝ), 0 < σ → σ ≤ a / (2 * (d : ℝ)^3) → (d : ℝ)^3 ≤ σ * q →
    ∃ B : Reduct d s p → Submodule (ZMod p) (P.V → ZMod p),
      (∀ g, LinearMap.range (P.F g).mulVecLin ≤ B g) ∧
      (∀ g, (Module.finrank (ZMod p) (B g) : ℝ) ≤
        (1 + 4 * (d : ℝ)^3 * σ / a) * Fintype.card P.B) ∧
      ∀ g D, Horizontal S g D → ∀ (t : W p s (ZMod p)) (b : P.B),
        ∃ w : P.V → Polynomial (ZMod p),
          (∀ v, (w v).natDegree ≤ D * (4 * d^2 * q)) ∧
          (∀ v, (w v).eval (W.base t) = P.F (Unitriangular.map (evalRingHom t) g) v b) ∧
          ∀ x (h : ℕ), (h : ℝ) + 1 ≤ σ * q →
            (fun v => (taylor (W.base x) (w v)).coeff h) ∈ B (Unitriangular.map (evalRingHom x) g)
public def Families.Strong (S : Shape d s) (P : Families d s) (a : ℝ) (q : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Supports S (P p) a q
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.CentralShift
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open OAI.NumberTheory.ABC.Decoder OAI.LinearAlgebra Filter Real NumberField HorizontalPacket
open OAI.NumberTheory.ABC.Transport (Box)
public def box (R : Type) [CommRing R] (d : ℕ) (L : ℝ) : Box d L → G d R :=
  fun x ↦ Unitriangular.map (Int.castRingHom R) x.val
public def ShiftBound : Prop :=
  ∀ (s r : ℕ) [NeZero s], 10^6 ≤ s → 0 < r →
    ∃ d ≥ s, ∃ S : Shape d s, ∀ [NeZero d],
      ∀ {a R L : ℝ}, 0 < a → a ≤ 1 / 4 → (d : ℝ) ≤ R → 1 / a ≤ R → R^8 ≤ L →
      ∃ C : ℝ, 1 ≤ C ∧ ∀ {K : Type} [Field K] [NumberField K]
          {y : 𝓞 K} {J budget : ℝ},
        0 ≤ J → 1 ≤ budget → Encoding.Encoded s r y J budget →
        ∃ e : ℕ, ∀ᶠ q : ℕ in atTop, ∀ P : Families d s, P.Strong S a q →
          ∃ D : ℕ, D ≤ q^e ∧
            AlgebraicTransport.Shuttle K P (box (𝓞 K) d L) (fun x ↦ box _ d L x * central d y)
              ((q : ℝ) * C * (J + budget)) (8 * exp (-L / (64 * (d : ℝ)))) D
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end


-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.RowCost
section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.RowCost
open Matrix NumberField
variable {ι κ τ K : Type} [Field K]
variable [Fintype κ] {R : Matrix ι κ (𝓞 K)} {h k : ℝ}
theorem mono (hR : RowCost K R h) (hh : h ≤ k) : RowCost K R k :=
  fun v i => (hR v i).trans (Real.exp_le_exp.mpr hh)
theorem entry_le (hR : RowCost K R h) (v : InfinitePlace K) (i : ι) (j : κ) :
    v (R i j) ≤ Real.exp h :=
  (Finset.single_le_sum (fun x _ => apply_nonneg v (R i x : K))
    (Finset.mem_univ j)).trans (hR v i)
theorem one [DecidableEq κ] : RowCost K (1 : Matrix κ κ (𝓞 K)) 0 := by
  intro v i
  simp [one_apply, apply_ite]
theorem submatrix {σ : Type} [Fintype σ] (hR : RowCost K R h)
    (f : τ → ι) (g : σ ≃ κ) : RowCost K (R.submatrix f g) h := by
  intro v t
  exact le_trans (g.sum_comp (fun j => v (R (f t) j))).le (hR v (f t))
theorem blockDiagonal [Fintype τ] [DecidableEq τ] {Q : τ → Matrix ι κ (𝓞 K)}
    (hQ : ∀ t, RowCost K (Q t) h) : RowCost K (blockDiagonal Q) h := by
  rintro v ⟨i, t⟩
  simpa [Fintype.sum_prod_type, blockDiagonal_apply, apply_ite] using hQ t v i
theorem mul [Fintype τ] {S : Matrix κ τ (𝓞 K)}
    (hR : RowCost K R h) (hS : RowCost K S k) : RowCost K (R * S) (h + k) := by
  intro v i
  calc
    _ ≤ ∑ t, ∑ j, v (R i j) * v (S j t) := by
      simp only [mul_apply, map_sum, _root_.map_mul (algebraMap (𝓞 K) K), ← _root_.map_mul v]
      exact Finset.sum_le_sum fun _ _ => v.1.sum_le _ _
    _ ≤ ∑ j, v (R i j) * Real.exp k := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hS v j) (apply_nonneg _ _)
    _ ≤ _ := by
      rw [← Finset.sum_mul, Real.exp_add]
      exact mul_le_mul_of_nonneg_right (hR v i) (Real.exp_pos _).le
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.RowCost
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Composition
section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
open OAI.LinearAlgebra OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Transport (discrepancy discrepancy_apply discrepancy_mul discrepancy_blockDiagonal)
open OAI.NumberTheory.ABC.Decoder NumberField Matrix OAI.NumberTheory.Transcendence.MatrixApprox Filter
variable {d s : ℕ} [NeZero s] {K A : Type} [Field K] [CommRing A] [Algebra (𝓞 K) A]
variable {ι κ : Type} [Fintype ι] [Fintype κ]
theorem Leaks.reindex {p : ℕ} [Fact p.Prime] {V : Type} {P : Packet V p}
    {x y : ι → V} {M : Matrix ι ι (ZMod p)} {ℓ : ℝ} (t : Leaks P x y M ℓ)
    (e f : κ ≃ ι) :
    Leaks P (x ∘ e) (y ∘ f) (M.submatrix f e) ℓ := by
  have eq :
      discrepancy (P.F ∘ (x ∘ e)) (P.F ∘ (y ∘ f)) (M.submatrix f e) =
        (discrepancy (P.F ∘ x) (P.F ∘ y) M).submatrix
          (fun i => (f i.1, i.2)) (fun j => (e j.1, j.2)) := by
    ext
    rfl
  rw [Leaks, Fintype.card_congr e, eq]
  exact LowRank.submatrix t _ _
namespace Good
section
variable {P : Family d s} {x y z : ι → G d A}
  {R S : Matrix ι ι (𝓞 K)} {h h' ℓ ℓ' : ℝ}
theorem mk' [i : DecidableEq ι]
    (hd : R.det ≠ 0) (hr : RowCost K R h)
    (hl : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : A →+* W p s (ZMod p))
      (g : G d (W p s (ZMod p))),
      Leaks (P p) (fun i => g * Unitriangular.map φ (x i)) (fun i => g * Unitriangular.map φ (y i))
        (R.map (residue K φ)) ℓ) :
    Good K P x y R h ℓ := by
  refine ⟨?_, hr, hl⟩
  intro i'
  obtain rfl : i' = i := Subsingleton.elim _ _
  exact hd
theorem mono (t : Good K P x y R h ℓ) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Good K P x y R h' ℓ' := by
  refine ⟨t.det_ne, t.row.mono hh, ?_⟩
  filter_upwards [t.leaks] with p hp
  intro _ φ g
  apply LowRank.mono (hp φ g)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
theorem trans (t : Good K P x y R h ℓ) (u : Good K P y z S h' ℓ') :
    Good K P x z (S * R) (h + h') (ℓ + ℓ') := by
  constructor
  · intro _
    rw [det_mul]
    exact mul_ne_zero u.det_ne t.det_ne
  · rw [add_comm]; exact u.row.mul t.row
  filter_upwards [t.leaks, u.leaks] with p ht hu
  intro _ φ g
  unfold Leaks
  rw [Matrix.map_mul, discrepancy_mul _ ((P p).F ∘ (fun i => g * Unitriangular.map φ (y i))),
    add_mul, add_mul]
  exact (LowRank.mul_left (ht φ g) _).add (LowRank.mul_right (hu φ g) _)
theorem reindex (t : Good K P x y R h ℓ) (e f : κ ≃ ι) :
    Good K P (x ∘ e) (y ∘ f) (R.submatrix f e) h ℓ := by
  classical
  apply mk'
  · change (Matrix.reindex f.symm e.symm R).det ≠ 0
    rw [det_reindex]
    apply mul_ne_zero _ t.det_ne
    exact ((Units.isUnit _).map (Int.castRingHom _)).ne_zero
  · exact t.row.submatrix f e
  filter_upwards [t.leaks] with p ht
  intro _ φ g
  exact (ht φ g).reindex e f
theorem blockDiagonal [DecidableEq κ] {B : κ → Matrix ι ι (𝓞 K)}
    {x y : ι × κ → G d A}
    (t : ∀ k, Good K P (fun i => x (i, k)) (fun i => y (i, k)) (B k) h ℓ) :
    Good K P x y (blockDiagonal B) h ℓ := by
  classical
  apply mk'
  · rw [det_blockDiagonal]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => (t k).det_ne
  · exact RowCost.blockDiagonal (fun k => (t k).row)
  filter_upwards [eventually_all.mpr fun k => (t k).leaks] with p ht
  intro _ φ g
  unfold Leaks
  rw [blockDiagonal_map _ _ (_root_.map_zero _), discrepancy_blockDiagonal]
  refine ((LowRank.blockDiagonal (fun k => ht k φ g)).submatrix _ _).mono ?_
  rw [Fintype.card_prod, Nat.cast_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact le_of_eq (by ring)
theorem one [DecidableEq ι] (P : Family d s)
    (hxy : (Nat.card {i // x i ≠ y i} : ℝ) ≤ ℓ * Fintype.card ι) :
    Good K P x y 1 0 ℓ := by
  classical
  refine mk' (by rw [det_one]; exact one_ne_zero) RowCost.one ?_
  apply Eventually.of_forall
  intro p _ φ g
  unfold Leaks
  rw [Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _)]
  refine (LowRank.of_cols (fun j => x j.1 ≠ y j.1) ?_).mono ?_
  · rintro ⟨i, v⟩ ⟨j, b⟩ h
    have hj : x j = y j := not_not.mp h
    by_cases hij : i = j
    · subst j
      simp only [discrepancy_apply, Function.comp_apply, hj, sub_self, mul_zero]
    · simp only [discrepancy_apply, one_apply_ne hij, zero_mul]
  · rw [Fintype.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd
          (p := fun i => x i ≠ y i)), Fintype.card_prod, Nat.cast_mul,
          ← Nat.card_eq_fintype_card]
    exact mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg _)
end
theorem leftTranslate {P : Family d s} {x y : ι → G d A}
    {R : Matrix ι ι (𝓞 K)} {h ℓ : ℝ} (t : Good K P x y R h ℓ) (g : G d A) :
    Good K P (g * x ·) (g * y ·) R h ℓ := by
  refine ⟨t.det_ne, t.row, ?_⟩
  filter_upwards [t.leaks] with p ht
  intro _ φ a
  simpa only [mul_assoc, _root_.map_mul] using ht φ (a * Unitriangular.map φ g)
theorem eventually_leaks {P : Family d s} {x y : ι → G d A}
    {R : Matrix ι ι (𝓞 K)} {h ℓ : ℝ} (t : Good K P x y R h ℓ) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : A →+* W p s (ZMod p)),
      Leaks (P p) (Unitriangular.map φ ∘ x) (Unitriangular.map φ ∘ y) (R.map (residue K φ)) ℓ := by
  filter_upwards [t.leaks] with p ht
  intro _ φ
  simpa only [one_mul, Function.comp_def] using ht φ 1
end Good
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.List
section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
open OAI.NumberTheory.ABC.Transport (Match)
open OAI.NumberTheory.ABC.Decoder NumberField
variable {d s : ℕ} [NeZero s] {K A : Type} [Field K] [CommRing A] [Algebra (𝓞 K) A]
variable {ι κ : Type} [Fintype ι] [Fintype κ] {x y z : ι → G d A} {h h' ℓ ℓ' : ℝ}
section
variable {P : Family d s}
namespace Trip
theorem mono (t : Trip K P x y h ℓ) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Trip K P x y h' ℓ' := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, t.mono hh hl⟩
theorem trans (t : Trip K P x y h ℓ) (u : Trip K P y z h' ℓ') :
    Trip K P x z (h + h') (ℓ + ℓ') := by
  obtain ⟨_, t⟩ := t
  obtain ⟨_, u⟩ := u
  exact ⟨_, t.trans u⟩
theorem reindex (t : Trip K P x y h ℓ) (e f : κ ≃ ι) :
    Trip K P (x ∘ e) (y ∘ f) h ℓ := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, t.reindex e f⟩
theorem of_match (P : Family d s) (hm : Match x y ℓ) :
    Trip K P x y 0 ℓ := by
  classical
  obtain ⟨e, he⟩ := hm
  have t : Trip K P x (y ∘ e) 0 ℓ := ⟨_, Good.one P he⟩
  simpa [Function.comp_assoc] using t.reindex (.refl _) e.symm
theorem batch {x y : ι × κ → G d A}
    (t : ∀ i, Trip K P (fun k => x (i, k)) (fun k => y (i, k)) h ℓ) :
    Trip K P x y h ℓ := by
  classical
  choose R ht using t
  have u : Trip K P (x ∘ Prod.swap) (y ∘ Prod.swap) h ℓ :=
    ⟨_, Good.blockDiagonal ht⟩
  exact u.reindex (.prodComm ι κ) (.prodComm ι κ)
end Trip
namespace Ride
theorem mono (t : Ride K P x y h ℓ) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Ride K P x y h' ℓ' :=
  ⟨t.forward.mono hh hl, t.backward.mono hh hl⟩
theorem symm (t : Ride K P x y h ℓ) : Ride K P y x h ℓ :=
  ⟨t.backward, t.forward⟩
theorem trans (t : Ride K P x y h ℓ) (u : Ride K P y z h' ℓ') :
    Ride K P x z (h + h') (ℓ + ℓ') := by
  refine ⟨t.forward.trans u.forward, ?_⟩
  rw [add_comm h, add_comm ℓ]
  exact u.backward.trans t.backward
theorem reindex₂ (t : Ride K P x y h ℓ) (e f : κ ≃ ι) :
    Ride K P (x ∘ e) (y ∘ f) h ℓ :=
  ⟨t.forward.reindex e f, t.backward.reindex f e⟩
theorem reindex (t : Ride K P x y h ℓ) (e : κ ≃ ι) :
    Ride K P (x ∘ e) (y ∘ e) h ℓ :=
  t.reindex₂ e e
theorem of_match (P : Family d s) (hm : Match x y ℓ) :
    Ride K P x y 0 ℓ :=
  ⟨Trip.of_match P hm, Trip.of_match P hm.symm⟩
theorem refl (P : Family d s) (x : ι → G d A) : Ride K P x x 0 0 := by
  apply of_match
  exact ⟨.refl _, by simp⟩
theorem batch {x y : ι × κ → G d A}
    (t : ∀ i, Ride K P (fun k => x (i, k)) (fun k => y (i, k)) h ℓ) :
    Ride K P x y h ℓ :=
  ⟨Trip.batch fun i => (t i).forward, Trip.batch fun i => (t i).backward⟩
end Ride
end
section Translation
variable {P : Family d s}
theorem Trip.leftTranslate (t : Trip K P x y h ℓ) (g : G d A) :
    Trip K P (g * x ·) (g * y ·) h ℓ := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, t.leftTranslate g⟩
theorem Ride.leftTranslate (t : Ride K P x y h ℓ) (g : G d A) :
    Ride K P (g * x ·) (g * y ·) h ℓ :=
  ⟨t.forward.leftTranslate g, t.backward.leftTranslate g⟩
end Translation
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Reindexing
section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
open OAI.NumberTheory.ABC.Transport (Match EvenFibers)
open OAI.NumberTheory.ABC.Decoder NumberField
variable {d s : ℕ} [NeZero s] {K A : Type} [Field K] [CommRing A] [Algebra (𝓞 K) A]
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
    {h h' ℓ ℓ' : ℝ} {D E : ℕ}
section
variable {P : Family d s}
theorem Ride.pullback {x y : ι → G d A} (t : Ride K P x y h ℓ)
    {f : κ → ι} (hf : EvenFibers f) :
    Ride K P (x ∘ f) (y ∘ f) h ℓ := by
  obtain ⟨e, he⟩ := hf.exists_prod
  let d := Fintype.card κ / Fintype.card ι
  have u : Ride K P (fun i : Fin d × ι => x i.2) (fun i => y i.2) h ℓ :=
    Ride.batch fun _ => t
  have : f = fun j => (e j).1 := funext fun j => (he j).symm
  rw [this]
  exact u.reindex (e.trans (.prodComm _ _))
namespace Shuttle
variable {x : ι → G d A} {y : κ → G d A}
theorem of_ride [Nonempty τ] {f : τ → ι} {g : τ → κ}
    (hf : EvenFibers f) (hg : EvenFibers g) (t : Ride K P (x ∘ f) (y ∘ g) h ℓ) :
    Shuttle K P x y h ℓ (Fintype.card τ) := by
  refine ⟨Fintype.card_pos, hf.dvd, hg.dvd, ?_⟩
  intro σ _ f' g' hd hf' hg'
  obtain ⟨a, ha⟩ := EvenFibers.exists_of_dvd hd
  obtain ⟨e, he⟩ := hf'.exists_perm (hf.comp ha)
  obtain ⟨d, hd⟩ := hg'.exists_perm (hg.comp ha)
  rw [funext he, funext hd]
  exact (t.pullback ha).reindex₂ e d
theorem of_ride_self [Nonempty ι] {w : ι → G d A} (t : Ride K P x w h ℓ) :
    Shuttle K P x w h ℓ (Fintype.card ι) :=
  of_ride EvenFibers.id EvenFibers.id t
theorem of_match [Nonempty ι] (P : Family d s) {w : ι → G d A}
    (hm : Match x w ℓ) :
    Shuttle K P x w 0 ℓ (Fintype.card ι) :=
  of_ride_self (Ride.of_match P hm)
theorem refl [Nonempty ι] (P : Family d s) (x : ι → G d A) :
    Shuttle K P x x 0 0 (Fintype.card ι) :=
  of_ride_self (Ride.refl P x)
theorem symm (t : Shuttle K P x y h ℓ D) : Shuttle K P y x h ℓ D :=
  ⟨t.pos, t.right, t.left, fun hd hf hg => (t.ride hd hg hf).symm⟩
theorem mono (t : Shuttle K P x y h ℓ D) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Shuttle K P x y h' ℓ' D :=
  ⟨t.pos, t.left, t.right, fun hd hf hg => (t.ride hd hf hg).mono hh hl⟩
theorem enlarge (t : Shuttle K P x y h ℓ D) (hE : 0 < E) (hd : D ∣ E) :
    Shuttle K P x y h ℓ E :=
  ⟨hE, t.left.trans hd, t.right.trans hd, fun he => t.ride (hd.trans he)⟩
theorem trans_same {z : τ → G d A} (t : Shuttle K P x y h ℓ D)
    (u : Shuttle K P y z h' ℓ' D) :
    Shuttle K P x z (h + h') (ℓ + ℓ') D := by
  refine ⟨t.pos, t.left, u.right, ?_⟩
  intro σ _ f g hd hf hg
  obtain ⟨a, ha⟩ := EvenFibers.exists_of_dvd (t.right.trans hd)
  exact (t.ride hd hf ha).trans (u.ride hd ha hg)
theorem trans {z : τ → G d A} (t : Shuttle K P x y h ℓ D)
    (u : Shuttle K P y z h' ℓ' E) :
    Shuttle K P x z (h + h') (ℓ + ℓ') (D * E) := by
  have hDE := Nat.mul_pos t.pos u.pos
  exact (t.enlarge hDE (dvd_mul_right _ _)).trans_same (u.enlarge hDE (dvd_mul_left _ _))
end Shuttle
end
theorem Shuttle.leftTranslate {P : Family d s} {x : ι → G d A} {y : κ → G d A}
    (t : Shuttle K P x y h ℓ D) (a : G d A) :
    Shuttle K P (a * x ·) (a * y ·) h ℓ D :=
  ⟨t.pos, t.left, t.right, fun hd hf hg => (t.ride hd hf hg).leftTranslate a⟩
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Coefficients
section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
open OAI.NumberTheory.ABC.Witt Filter NumberField
theorem cast_surjective (p s : ℕ) [Fact p.Prime] :
    Function.Surjective (Int.castRingHom (W p s (ZMod p))) := by
  intro y
  let e := (TruncatedWittVector.zmodEquivTrunc p s).trans W.mathRingEquiv.symm
  obtain ⟨z, rfl⟩ := e.surjective y
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z
  exact ⟨n, (map_intCast e n).symm⟩
variable {K : Type*} [Field K]
theorem eventually_ne_zero {x : 𝓞 K} (hx : x ≠ 0) :
    ∀ᶠ p : ℕ in atTop, ∀ φ : 𝓞 K →+* ZMod p, φ x ≠ 0 := by
  obtain ⟨n, hn, hd⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) x).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero hx)
  filter_upwards [eventually_gt_atTop n.natAbs] with p hp φ h0
  have hz : (n : ZMod p) = 0 := by simpa [h0] using map_dvd φ hd
  have hdiv : (p : ℤ) ∣ n := (CharP.intCast_eq_zero_iff _ p n).mp hz
  exact hp.not_ge <| Nat.le_of_dvd (Int.natAbs_pos.mpr hn)
    (by simpa using Int.natAbs_dvd_natAbs.mpr hdiv)
theorem eventually_witt_isUnit {x : 𝓞 K} (hx : x ≠ 0) (s : ℕ) [NeZero s] :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : 𝓞 K →+* W p s (ZMod p)), IsUnit (φ x) := by
  filter_upwards [eventually_ne_zero hx] with p hp _ φ
  exact (W.isUnit_iff _).mpr (isUnit_iff_ne_zero.mpr <| hp (W.base.comp φ))
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.ChangeOfRings
section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
open NumberField Filter HorizontalPacket OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Decoder OAI.LinearAlgebra
variable {d s : ℕ} [NeZero s] {ι κ : Type} [Fintype ι] [Fintype κ]
variable {P : Families d s} {h ℓ : ℝ} {D : ℕ}
section Integer
variable (K R : Type) [Field K] [CharZero K] [CommRing R] [Algebra (𝓞 K) R]
  {x y : ι → G d ℤ}
theorem Good.of_int {M : Matrix ι ι ℤ} (t : OAI.NumberTheory.ABC.Transport.Good P.onInt x y M h ℓ) :
    Good K P (Unitriangular.map (Int.castRingHom R) ∘ x) (Unitriangular.map (Int.castRingHom R) ∘ y)
      (M.map (Int.castRingHom _)) h ℓ := by
  constructor
  · intro _
    change ((Int.castRingHom (𝓞 K)).mapMatrix _).det ≠ 0
    rw [← RingHom.map_det, Int.coe_castRingHom]
    exact Int.cast_ne_zero.mpr t.det_ne
  · intro v i
    simpa [InfinitePlace.map_intCast, Int.norm_eq_abs] using t.row i
  filter_upwards [t.leaks] with p hp _ φ g
  have he : (M.map (Int.castRingHom _)).map (residue K φ) = OAI.NumberTheory.ABC.Transport.red p M := by
    ext i j
    simp [OAI.NumberTheory.ABC.Transport.red]
  obtain ⟨z, rfl⟩ := Unitriangular.map_surjective (cast_surjective p s) g
  have hc : φ.comp (Int.castRingHom R) = Int.castRingHom _ := Subsingleton.elim _ _
  rw [he]
  simp only [Function.comp_apply, ← Unitriangular.map_comp, hc, ← map_mul]
  exact hp z
theorem Trip.of_int (t : OAI.NumberTheory.ABC.Transport.Trip P.onInt x y h ℓ) :
    Trip K P (Unitriangular.map (Int.castRingHom R) ∘ x) (Unitriangular.map (Int.castRingHom R) ∘ y) h ℓ := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, Good.of_int K R t⟩
theorem Ride.of_int (t : OAI.NumberTheory.ABC.Transport.Ride P.onInt x y h ℓ) :
    Ride K P (Unitriangular.map (Int.castRingHom R) ∘ x) (Unitriangular.map (Int.castRingHom R) ∘ y) h ℓ :=
  ⟨Trip.of_int K R t.forward, Trip.of_int K R t.backward⟩
theorem Shuttle.of_int {y : κ → G d ℤ} (t : OAI.NumberTheory.ABC.Transport.Shuttle P.onInt x y h ℓ D) :
    Shuttle K P (Unitriangular.map (Int.castRingHom R) ∘ x)
      (Unitriangular.map (Int.castRingHom R) ∘ y) h ℓ D :=
  ⟨t.pos, t.left, t.right, fun hd hf hg => Ride.of_int K R (t.ride hd hf hg)⟩
end Integer
section Localization
variable {K R : Type} [Field K] [CommRing R] [Algebra (𝓞 K) R]
  {x y : ι → G d (𝓞 K)}
  (u : 𝓞 K) (hu : u ≠ 0) [IsLocalization.Away u R]
include hu
theorem Good.delocalize {M : Matrix ι ι (𝓞 K)}
    (t : Good K P (Unitriangular.map (algebraMap (𝓞 K) R) ∘ x)
      (Unitriangular.map (algebraMap (𝓞 K) R) ∘ y) M h ℓ) :
    Good K P x y M h ℓ := by
  refine ⟨t.det_ne, t.row, ?_⟩
  filter_upwards [t.leaks, eventually_witt_isUnit hu s] with p hp hp' _ φ g
  obtain ⟨ψ, rfl⟩ : ∃ ψ : R →+* W p s (ZMod p), ψ.comp (algebraMap (𝓞 K) R) = φ :=
    ⟨_, IsLocalization.Away.lift_comp u (hp' φ)⟩
  exact hp ψ g
theorem Trip.delocalize
    (t : Trip K P (Unitriangular.map (algebraMap (𝓞 K) R) ∘ x)
      (Unitriangular.map (algebraMap (𝓞 K) R) ∘ y) h ℓ) :
    Trip K P x y h ℓ := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, Good.delocalize u hu t⟩
theorem Ride.delocalize
    (t : Ride K P (Unitriangular.map (algebraMap (𝓞 K) R) ∘ x)
      (Unitriangular.map (algebraMap (𝓞 K) R) ∘ y) h ℓ) :
    Ride K P x y h ℓ :=
  ⟨Trip.delocalize u hu t.forward, Trip.delocalize u hu t.backward⟩
theorem Shuttle.delocalize {y : κ → G d (𝓞 K)}
    (t : Shuttle K P (Unitriangular.map (algebraMap (𝓞 K) R) ∘ x)
      (Unitriangular.map (algebraMap (𝓞 K) R) ∘ y) h ℓ D) :
    Shuttle K P x y h ℓ D :=
  ⟨t.pos, t.left, t.right, fun hd hf hg => Ride.delocalize u hu (t.ride hd hf hg)⟩
end Localization
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Curves
section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open Polynomial OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder
variable {d s : ℕ}
namespace Shape
variable (S : Shape d s)
include S in
lemma le : s ≤ d :=
  Nat.le_of_succ_le_succ (by simpa using Fintype.card_le_of_surjective _ S.onto)
lemma jump_le (r : Root d) : S.jump r ≤ s :=
  (Nat.sub_le ..).trans (Nat.le_of_lt_succ (S.wt r.j).isLt)
lemma jump_add (r : Root d) (k : r.Mid) :
    S.jump (r.left k) + S.jump (r.right k) = S.jump r := by
  have := S.mono k.property.1.le
  have := S.mono k.property.2.le
  simp only [jump, Root.left_i, Root.left_j, Root.right_i, Root.right_j]
  omega
@[simp] lemma jump_top [NeZero d] : S.jump (Root.top d) = s := by
  obtain ⟨i, hi⟩ := S.onto 0
  obtain ⟨j, hj⟩ := S.onto (Fin.last s)
  have := S.mono (Fin.zero_le i)
  have := S.mono (Fin.le_last j)
  simp only [jump, Root.top_i, Root.top_j]
  have : (S.wt i).val = 0 := congrArg Fin.val hi
  have : (S.wt j).val = s := congrArg Fin.val hj
  omega
lemma jump_simple (i : Fin d) : S.jump (Root.simple i) ≤ 1 := by
  simp only [jump, Root.simple_i, Root.simple_j]
  by_contra! h
  obtain ⟨j, hj⟩ := S.onto ⟨(S.wt i.castSucc).val + 1, by omega⟩
  have : (S.wt j).val = (S.wt i.castSucc).val + 1 := congrArg Fin.val hj
  rcases le_or_gt j i.castSucc with h₀|h₀
  · have := S.mono h₀
    omega
  · have := S.mono (show i.succ ≤ j from h₀)
    omega
end Shape
variable {R A T : Type} [CommRing R] [CommRing A] [CommRing T]
  {S : Shape d s} {g : G d (Polynomial R)} {D : ℕ}
lemma eval₂_map_curve (g : G d (Polynomial R)) (f : R →+* T) (h : T →+* A) (x : A) :
    Unitriangular.map (eval₂RingHom h x) (Unitriangular.map (mapRingHom f) g) =
      Unitriangular.map (eval₂RingHom (h.comp f) x) g :=
  entry_ext fun _ => eval₂_map f h x
lemma eval_map_curve (g : G d (Polynomial R)) (f : R →+* T) (x : R) :
    Unitriangular.map (evalRingHom (f x)) (Unitriangular.map (mapRingHom f) g) =
      Unitriangular.map f (Unitriangular.map (evalRingHom x) g) :=
  entry_ext fun r => by simp
lemma Horizontal.map (hg : Horizontal S g D) (f : R →+* T) :
    Horizontal S (Unitriangular.map (mapRingHom f) g) D where
  pos := hg.pos
  deg r := natDegree_map_le.trans (hg.deg r)
  dvd h x z r := by
    rw [eval₂_map_curve, eval₂_map_curve]
    exact hg.dvd _ _ _ _
lemma eval₂_taylor_curve (g : G d (Polynomial R)) (f : R →+* A) (t : R) (x : A) :
    Unitriangular.map (eval₂RingHom f x) (Unitriangular.map (taylorAlgHom t).toRingHom g) =
      Unitriangular.map (eval₂RingHom f (x + f t)) g :=
  entry_ext fun _ => by simp [taylor_apply, eval₂_comp]
lemma eval_taylor_curve (g : G d (Polynomial R)) (t x : R) :
    Unitriangular.map (evalRingHom x) (Unitriangular.map (taylorAlgHom t).toRingHom g) =
      Unitriangular.map (evalRingHom (x + t)) g :=
  eval₂_taylor_curve _ _ _ _
lemma Horizontal.translate (hg : Horizontal S g D) (t : R) :
    Horizontal S (Unitriangular.map (taylorAlgHom t).toRingHom g) D where
  pos := hg.pos
  deg r := (natDegree_taylor _ t).trans_le (hg.deg r)
  dvd f x z r := by
    rw [eval₂_taylor_curve, eval₂_taylor_curve, add_right_comm x z]
    exact hg.dvd _ _ _ _
lemma eval₂_C_matrix (h : G d R) (f : R →+* A) (x : A) :
    Unitriangular.map (eval₂RingHom f x) (Unitriangular.map C h) = Unitriangular.map f h :=
  entry_ext fun _ => by simp
lemma eval_C_matrix (h : G d R) (x : R) :
    Unitriangular.map (evalRingHom x) (Unitriangular.map C h) = h :=
  eval₂_C_matrix h (RingHom.id _) x
lemma Horizontal.left (hg : Horizontal S g D) (h : G d R) :
    Horizontal S (Unitriangular.map C h * g) D where
  pos := hg.pos
  deg r := by
    rw [entry_mul]
    refine natDegree_add_le_of_degree_le ?_ ?_
    · exact natDegree_add_le_of_degree_le (by simp) (hg.deg _)
    · exact natDegree_sum_le_of_forall_le _ _ fun _ _ =>
        (natDegree_C_mul_le ..).trans (hg.deg _)
  dvd f x z r := by
    rw [map_mul, map_mul, eval₂_C_matrix, eval₂_C_matrix, mul_inv_rev,
      mul_assoc, inv_mul_cancel_left]
    exact hg.dvd _ _ _ _
lemma horizontal_simple (S : Shape d s) (i : Fin d) :
    Horizontal S (simple i (X : Polynomial R)) 1 where
  pos := Nat.one_pos
  deg r := by rw [entry_simple]; split; exact natDegree_X_le; simp
  dvd f x z r := by
    rw [map_simple, map_simple]
    simp only [coe_eval₂RingHom, eval₂_X]
    rw [simple_add, inv_mul_cancel_left, entry_simple]
    split
    · subst r
      simpa using (pow_dvd_pow z (S.jump_simple i))
    · exact dvd_zero _
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Lines
section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open Polynomial OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Witt
theorem Families.Strong.onInt {d s : ℕ} [NeZero s] {S : Shape d s}
    {P : Families d s} {a : ℝ} {q : ℕ} (h : P.Strong S a q) :
    P.onInt.Strong a q := by
  intro p _
  refine ⟨(h p).dim, (h p).pop, ?_⟩
  intro σ hσ hσ' hq
  obtain ⟨B, hsub, hsize, hw⟩ := (h p).curve σ hσ hσ' hq
  let f := Unitriangular.map (Int.castRingHom (W p s (ZMod p))) (n := d+1)
  refine ⟨fun g => B (f g), fun g => hsub _, fun g => hsize _, fun g i t b => ?_⟩
  obtain ⟨w, wd, we, ws⟩ := hw _ _ ((horizontal_simple S i).left (f g)) (t : W p s (ZMod p)) b
  have eval_line (x : ℤ) :
      Unitriangular.map (evalRingHom (x : W p s (ZMod p))) (Unitriangular.map C (f g) * simple i X) =
        f (g * simple i x) := by simp [eval_C_matrix, f]
  exact ⟨w, by simpa only [one_mul] using! wd,
    by simpa only [map_intCast, eval_line] using! we,
    fun x h' hh => by simpa only [map_intCast, eval_line] using! ws x h' hh⟩
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end

namespace OMA.R_Erdos208_erdos_208_parts_i_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.ShiftBound

def H2 : Prop := OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.ShiftBound → OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.NoTransport → OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.ListObstruction

theorem main : H1 → H2 → OMA.R_Erdos208_erdos_208_parts_i_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun s h => h s

end OMA.R_Erdos208_erdos_208_parts_i_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
