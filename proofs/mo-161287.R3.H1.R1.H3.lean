import OMAReductions.R_mo_161287_R3_H1_R1

/-
改编自 Jeff Patti 的四色定理证明，移植到本题的置换表示和 Mathlib 版本。
https://github.com/jepatti/four-color/tree/main/lean/Proofs/4CT_20261222

MIT License

Copyright (c) 2026 Jeff Patti

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Third-party material

Files under upstream/ keep their own licences (see upstream/README.md).

Chris Emery's Lean 4 port (MIT). FourColor/Complete.lean, Discharge.lean,
Part.lean, RedpartSound.lean and Unavoidability.lean (in the src/ folders
under lean/Proofs/) are modified copies of port files, scripts/bprn.py in
the same folders is a modified copy of the port's scripts/build_pool.py, and
other Lean files in lean/ contain code adapted from the port; each of these
files says so in its header. Those parts remain under the port's MIT
licence, Copyright (c) 2026 Chris Emery, whose full text is in
upstream/lean-port/LICENSE.

Gonthier and Werner's Coq proof (CeCILL-B). This software uses data derived
from the Coq proof of the Four Color Theorem by Georges Gonthier and Benjamin
Werner (rocq-community/fourcolor, Copyright Microsoft Corporation and Inria),
which is distributed under the CeCILL-B Free Software Licence Agreement
(http://www.cecill.info): the configurations and discharging rules (through
the port), and the hub presentations (upstream/gonthier-coq/theories/proof/
present6.v to present11.v, the presentation data in lean/Proofs/*/*/inputs/,
and the Lean modules the generators write from them). This notice gives the
credit that CeCILL-B article 5.3.4 requires; keep it in redistributions of
this software, modified or not. lean/Proofs/4CT_20261222/RP/Statement.lean
transcribes the definitions of the Coq file theories/proof/realplane.v and is
itself under CeCILL-B; the full text is next to it in LICENSE.CeCILL-B.

Reference: G. Gonthier, "Formal Proof - The Four-Color Theorem", Notices of
the AMS 55 (11), 2008.

-/

-- FCT.Map
section
namespace FCT
open Equiv
universe u v
structure Map (D : Type u) where
  e : Perm D
  n : Perm D
  f : Perm D
  nfe : ∀ x, n (f (e x)) = x
namespace Map
variable {D : Type u} (M : Map D)
noncomputable def orbits (p : Perm D) : ℕ := Nat.card (Quotient (Perm.SameCycle.setoid p))
def Link (x y : D) : Prop := y = M.e x ∨ y = M.n x ∨ y = M.f x
noncomputable def components : ℕ :=
  Nat.card (Quotient (⟨Relation.EqvGen M.Link, Relation.EqvGen.is_equivalence _⟩ : Setoid D))
def Planar : Prop := Nat.card D + 2 * M.components = orbits M.e + orbits M.n + orbits M.f
def Bridgeless : Prop := ∀ x, ¬ M.f.SameCycle x (M.e x)
def Plain : Prop := ∀ x, M.e (M.e x) = x ∧ M.e x ≠ x
def Precubic : Prop := ∀ x, Function.minimalPeriod M.n x ≤ 3
noncomputable def faceSize (x : D) : ℕ := Function.minimalPeriod M.f x
def Coloring (k : D → Fin 4) : Prop := ∀ x, k (M.f x) = k x ∧ k (M.e x) ≠ k x
def FourColorable : Prop := ∃ k, M.Coloring k
def MinCounterexample {D : Type v} [Finite D] (M : Map D) : Prop :=
  M.Planar ∧ M.Bridgeless ∧ M.Plain ∧ M.Precubic ∧ ¬ M.FourColorable ∧
    ∀ {D' : Type v} [Finite D'] (M' : Map D'),
      M'.Planar → M'.Bridgeless → M'.Plain → M'.Precubic → Nat.card D' < Nat.card D →
        M'.FourColorable
end Map
def FourColorStatement : Prop :=
  ∀ {D : Type} [Finite D] (M : Map D), M.Planar → M.Bridgeless → M.FourColorable
end FCT
end

-- FCT.Adjacent
section
namespace FCT.Map
open Equiv Function Relation
universe u
variable {D : Type u} [DecidableEq D] [Finite D] (G : Map D)
def Cubic : Prop := ∀ x, G.n (G.n (G.n x)) = x
def NoPinch : Prop := ∀ x, ¬ G.f.SameCycle x (G.n x)
end FCT.Map
end

-- FCT.Charge
section
namespace FCT.Map
open Equiv Function Finset
universe u
variable {D : Type u} [Fintype D] [DecidableEq D]
open scoped Classical in
theorem card_class (g : Perm D) (y : D) :
    (univ.filter (fun z => g.SameCycle y z)).card = minimalPeriod g y := by
  have h1 : minimalPeriod g y = minimalPeriod (g • ·) y := rfl
  have hs : MulAction.orbit (Subgroup.zpowers g) y = {z | g.SameCycle y z} := by
    ext z
    simp only [MulAction.mem_orbit_iff, Set.mem_ofPred_eq, Perm.SameCycle]
    constructor
    · rintro ⟨⟨_, ⟨i, rfl⟩⟩, hi⟩; exact ⟨i, hi⟩
    · rintro ⟨i, hi⟩; exact ⟨⟨g ^ i, ⟨i, rfl⟩⟩, hi⟩
  rw [h1, MulAction.minimalPeriod_eq_card, ← Set.toFinset_card]
  congr 1
  simp only [hs, Set.toFinset_ofPred]
open scoped Classical in
theorem per_pos (g : Perm D) (y : D) : 0 < minimalPeriod g y := by
  rw [← card_class]; exact card_pos.2 ⟨y, by simp [Perm.SameCycle.refl]⟩
open scoped Classical in
theorem sum_inv_per (g : Perm D) :
    (∑ y, (1 : ℚ) / minimalPeriod g y) = (orbits g : ℚ) := by
  classical
  let Q := Quotient (Perm.SameCycle.setoid g)
  have hc : orbits g = Fintype.card Q := by
    unfold orbits; exact Nat.card_eq_fintype_card
  rw [hc, ← sum_fiberwise univ (fun y => (Quotient.mk _ y : Q))]
  rw [Fintype.card_eq_sum_ones, Nat.cast_sum]
  refine sum_congr rfl fun q _ => ?_
  induction q using Quotient.inductionOn with
  | h y =>
    have hfib : (univ.filter (fun z => (Quotient.mk _ z : Q) = Quotient.mk _ y)) =
        univ.filter (fun z => g.SameCycle y z) := by
      ext z; simp only [mem_filter, mem_univ, true_and, Quotient.eq]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
    rw [hfib]
    have : ∀ z ∈ univ.filter (fun z => g.SameCycle y z),
        (1 : ℚ) / minimalPeriod g z = 1 / minimalPeriod g y := by
      intro z hz
      simp only [mem_filter, mem_univ, true_and] at hz
      rw [← card_class g z, ← card_class g y]
      congr 3; ext w; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => hz.trans h, fun h => hz.symm.trans h⟩
    rw [sum_congr rfl this, sum_const, card_class, nsmul_eq_mul]
    have := per_pos g y
    have : (minimalPeriod g y : ℚ) ≠ 0 := by positivity
    rw [mul_one_div_cancel this]; simp
theorem per_iter (g : Perm D) (y : D) (j : ℕ) : minimalPeriod g ((g^[j]) y) = minimalPeriod g y := by
  have hz : y ∈ periodicPts g := mk_mem_periodicPts (per_pos g y) (isPeriodicPt_minimalPeriod g y)
  exact minimalPeriod_apply_iterate hz j
theorem per_le (g : Perm D) (y : D) : minimalPeriod g y ≤ Fintype.card D := by
  rw [← card_class]; exact card_le_univ _
theorem sum_cycle (g : Perm D) (h : D → ℚ) :
    (∑ y, (1 : ℚ) / minimalPeriod g y * ∑ j ∈ range (minimalPeriod g y), h ((g^[j]) y)) =
      ∑ y, h y := by
  set N := Fintype.card D + 1
  have e1 : ∀ y, (1 : ℚ) / minimalPeriod g y * ∑ j ∈ range (minimalPeriod g y), h ((g^[j]) y) =
      ∑ j ∈ range N, if j < minimalPeriod g y then h ((g^[j]) y) / minimalPeriod g y else 0 := by
    intro y
    have hle : minimalPeriod g y ≤ N := by have := per_le g y; omega
    rw [mul_sum, ← sum_range_add_sum_Ico _ hle]
    have : ∑ j ∈ Ico (minimalPeriod g y) N,
        (if j < minimalPeriod g y then h ((g^[j]) y) / minimalPeriod g y else 0) = 0 := by
      apply sum_eq_zero; intro j hj; simp only [mem_Ico] at hj
      have : ¬ j < minimalPeriod g y := by omega
      simp [this]
    rw [this, add_zero]
    refine sum_congr rfl fun j hj => ?_
    simp only [mem_range] at hj; simp only [hj, ite_true]; ring
  simp_rw [e1]
  rw [sum_comm]
  have e2 : ∀ j ∈ range N, (∑ y, if j < minimalPeriod g y then h ((g^[j]) y) / minimalPeriod g y
      else 0) = ∑ y, if j < minimalPeriod g y then h y / minimalPeriod g y else 0 := by
    intro j _
    have hb : (fun y => (g ^ j) y) = (g ^ j : Perm D) := rfl
    rw [← Equiv.sum_comp (g ^ j)⁻¹]
    refine sum_congr rfl fun z _ => ?_
    have hz : (g^[j]) ((g ^ j)⁻¹ z) = z := by
      rw [← Perm.coe_pow]; simp
    have hp : minimalPeriod g ((g ^ j)⁻¹ z) = minimalPeriod g z := by
      conv_rhs => rw [← hz]
      rw [per_iter]
    rw [hz, hp]
  rw [sum_congr rfl e2, sum_comm]
  refine sum_congr rfl fun y _ => ?_
  have hle : minimalPeriod g y ≤ N := by have := per_le g y; omega
  rw [← sum_range_add_sum_Ico _ hle]
  have : ∑ j ∈ Ico (minimalPeriod g y) N,
      (if j < minimalPeriod g y then h y / minimalPeriod g y else 0) = 0 := by
    apply sum_eq_zero; intro j hj; simp only [mem_Ico] at hj
    have : ¬ j < minimalPeriod g y := by omega
    simp [this]
  rw [this, add_zero]
  have : ∀ j ∈ range (minimalPeriod g y),
      (if j < minimalPeriod g y then h y / minimalPeriod g y else 0) = h y / minimalPeriod g y := by
    intro j hj; simp only [mem_range] at hj; simp [hj]
  rw [sum_congr rfl this, sum_const, card_range, nsmul_eq_mul]
  have : (minimalPeriod g y : ℚ) ≠ 0 := by have := per_pos g y; positivity
  rw [mul_div_cancel₀ _ this]
theorem per_prime (g : Perm D) (y : D) {k : ℕ} (hk : k.Prime) (h : (g^[k]) y = y) (h1 : g y ≠ y) :
    minimalPeriod g y = k := by
  have hd : minimalPeriod g y ∣ k := IsPeriodicPt.minimalPeriod_dvd h
  rcases hk.eq_one_or_self_of_dvd _ hd with h' | h'
  · exact absurd (minimalPeriod_eq_one_iff_isFixedPt.1 h') h1
  · exact h'
theorem orbits_const (g : Perm D) {k : ℕ} (_hk : 0 < k) (h : ∀ y, minimalPeriod g y = k) :
    (orbits g : ℚ) = Fintype.card D / k := by
  rw [← sum_inv_per]; simp only [h, sum_const, card_univ, nsmul_eq_mul]; ring
theorem components_pos [Nonempty D] (G : Map D) : 0 < G.components := by
  unfold components
  have : Finite (Quotient (⟨Relation.EqvGen G.Link, Relation.EqvGen.is_equivalence _⟩ :
    Setoid D)) := Quotient.finite _
  have : Nonempty (Quotient (⟨Relation.EqvGen G.Link, Relation.EqvGen.is_equivalence _⟩ :
    Setoid D)) := ⟨Quotient.mk _ (Classical.arbitrary D)⟩
  exact Nat.card_pos
noncomputable def hubCharge (G : Map D) (out : D → ℤ) (y : D) : ℤ :=
  10 * (6 - (minimalPeriod G.f y : ℤ)) + ∑ j ∈ range (minimalPeriod G.f y), out ((G.f^[j]) y)
theorem exists_pos [Nonempty D] (G : Map D) (hP : G.Planar) (hp : G.Plain) (hc : G.Cubic)
    (hn : G.NoPinch) (out : D → ℤ) (hout : 0 ≤ ∑ y, out y) : ∃ y, 0 < hubCharge G out y := by
  by_contra hall
  push Not at hall
  have he : ∀ y, minimalPeriod G.e y = 2 :=
    fun y => per_prime G.e y Nat.prime_two (by simp [(hp y).1]) (hp y).2
  have hnn : ∀ y, minimalPeriod G.n y = 3 := by
    intro y
    refine per_prime G.n y Nat.prime_three (by simpa using hc y) ?_
    intro h; apply hn y; rw [h]
  have hE := orbits_const G.e (by norm_num) he
  have hN := orbits_const G.n (by norm_num) hnn
  have hPl : (Fintype.card D : ℚ) + 2 * G.components = orbits G.e + orbits G.n + orbits G.f := by
    have := hP; unfold Planar at this; rw [Nat.card_eq_fintype_card] at this; exact_mod_cast this
  have hcp : (1 : ℚ) ≤ G.components := by exact_mod_cast components_pos G
  have hle : (∑ y, (hubCharge G out y : ℚ) / minimalPeriod G.f y) ≤ 0 := by
    apply sum_nonpos; intro y _
    have := per_pos G.f y
    exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hall y) (by positivity)
  have hsum : (∑ y, (hubCharge G out y : ℚ) / minimalPeriod G.f y) =
      60 * orbits G.f - 10 * Fintype.card D + ∑ y, (out y : ℚ) := by
    have h1 : ∀ y, (hubCharge G out y : ℚ) / minimalPeriod G.f y =
        60 * (1 / minimalPeriod G.f y) - 10 + (1 : ℚ) / minimalPeriod G.f y *
          ∑ j ∈ range (minimalPeriod G.f y), (out ((G.f^[j]) y) : ℚ) := by
      intro y
      have : (minimalPeriod G.f y : ℚ) ≠ 0 := by have := per_pos G.f y; positivity
      simp only [hubCharge]; push_cast
      field_simp
      ring
    simp_rw [h1]
    have hcy := sum_cycle G.f (fun z => (out z : ℚ))
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_inv_per, hcy]
    simp [mul_comm]
  rw [hsum] at hle
  have hout' : (0 : ℚ) ≤ ∑ y, (out y : ℚ) := by exact_mod_cast hout
  rw [hE, hN] at hPl
  nlinarith
end FCT.Map
end

theorem OMA.solution : OMA.R_mo_161287_R3_H1_R1.H3 := by
  classical
  rintro D ft ne e v f ⟨he,hp,hb⟩ pl cub np out ht
  let M : FCT.Map D := ⟨e,v,f,fun x => Equiv.congr_fun he x⟩
  exact FCT.Map.exists_pos M hp pl cub np out ht
