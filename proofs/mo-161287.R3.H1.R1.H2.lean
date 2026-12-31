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

-- FCT.Perm.SwapCycles
section
namespace FCT
open Equiv Function
universe u
variable {α : Type u}
noncomputable def ncyc (p : Perm α) : ℕ := Nat.card (Quotient (Perm.SameCycle.setoid p))
section Join
variable (s : Setoid α) (a b : α)
def joinRel (x y : α) : Prop := s x y ∨ (s x a ∧ s b y) ∨ (s x b ∧ s a y)
theorem joinRel_equiv : Equivalence (joinRel s a b) where
  refl x := Or.inl (s.refl x)
  symm := by
    rintro x y (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl (s.symm h)
    · exact Or.inr (Or.inr ⟨s.symm h2, s.symm h1⟩)
    · exact Or.inr (Or.inl ⟨s.symm h2, s.symm h1⟩)
  trans := by
    rintro x y z (h | ⟨h1, h2⟩ | ⟨h1, h2⟩) (k | ⟨k1, k2⟩ | ⟨k1, k2⟩)
    · exact Or.inl (s.trans h k)
    · exact Or.inr (Or.inl ⟨s.trans h k1, k2⟩)
    · exact Or.inr (Or.inr ⟨s.trans h k1, k2⟩)
    · exact Or.inr (Or.inl ⟨h1, s.trans h2 k⟩)
    · exact Or.inr (Or.inl ⟨h1, k2⟩)
    · exact Or.inl (s.trans h1 k2)
    · exact Or.inr (Or.inr ⟨h1, s.trans h2 k⟩)
    · exact Or.inl (s.trans h1 k2)
    · exact Or.inr (Or.inr ⟨h1, k2⟩)
def joinSetoid : Setoid α := ⟨joinRel s a b, joinRel_equiv s a b⟩
theorem card_joinSetoid [Finite α] (hab : ¬ s a b) :
    Nat.card (Quotient (joinSetoid s a b)) + 1 = Nat.card (Quotient s) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  let g : Quotient s → Quotient (joinSetoid s a b) :=
    Quotient.map' id (fun x y h => Or.inl h)
  let T : Finset (Quotient s) := Finset.univ.erase (Quotient.mk s b)
  have hinj : Set.InjOn g T := by
    intro p hp q hq hpq
    induction p using Quotient.inductionOn with | h x => ?_
    induction q using Quotient.inductionOn with | h y => ?_
    have hx : ¬ s x b := fun h => (Finset.mem_erase.1 hp).1 (Quotient.sound h)
    have hy : ¬ s y b := fun h => (Finset.mem_erase.1 hq).1 (Quotient.sound h)
    have : joinRel s a b x y := Quotient.exact hpq
    apply Quotient.sound
    rcases this with h | ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h
    · exact absurd (s.symm h2) hy
    · exact absurd h1 hx
  have himg : T.image g = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro r
    induction r using Quotient.inductionOn with | h x => ?_
    by_cases hx : s x b
    · refine Finset.mem_image.2 ⟨Quotient.mk s a, Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩, ?_⟩
      · exact fun h => hab (Quotient.exact h)
      · apply Quotient.sound
        exact Or.inr (Or.inl ⟨s.refl a, s.symm hx⟩)
    · exact Finset.mem_image.2 ⟨Quotient.mk s x,
        Finset.mem_erase.2 ⟨fun h => hx (Quotient.exact h), Finset.mem_univ _⟩, rfl⟩
  have h1 : T.card = Fintype.card (Quotient (joinSetoid s a b)) := by
    rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_univ]
  have h2 : T.card + 1 = Fintype.card (Quotient s) := by
    simp [T, Finset.card_erase_of_mem]
    have : 0 < Fintype.card (Quotient s) := Fintype.card_pos_iff.2 ⟨Quotient.mk s b⟩
    omega
  omega
end Join
section Walk
variable (σ : Perm α)
theorem iter_eq_pow (n : ℕ) (x : α) : (⇑σ)^[n] x = (σ ^ n) x := by
  rw [Perm.coe_pow]
theorem sameCycle_iter (n : ℕ) (x : α) : σ.SameCycle x ((⇑σ)^[n] x) := by
  rw [iter_eq_pow]; exact ⟨n, by simp⟩
theorem sameCycle_rec [Finite α] {R : α → α → Prop} (hR : Equivalence R)
    (hstep : ∀ x, R x (σ x)) {x y : α} (h : σ.SameCycle x y) : R x y := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  rw [← hn]; clear hn h
  induction n with
  | zero => exact hR.refl x
  | succ n ih => rw [pow_succ', Perm.mul_apply]; exact hR.trans ih (hstep _)
theorem periodic_pos [Finite α] (x : α) : 0 < minimalPeriod σ x := by
  apply minimalPeriod_pos_of_mem_periodicPts
  have hpos : 0 < orderOf σ := orderOf_pos σ
  refine ⟨orderOf σ, hpos, ?_⟩
  show (⇑σ)^[orderOf σ] x = x
  rw [iter_eq_pow, pow_orderOf_eq_one]; rfl
theorem iter_period (x : α) : (⇑σ)^[minimalPeriod σ x] x = x := iterate_minimalPeriod
theorem iter_ne_of_lt [Finite α] {x : α} {i : ℕ} (h0 : 0 < i) (hi : i < minimalPeriod σ x) :
    (⇑σ)^[i] x ≠ x := by
  intro h
  have := iterate_injOn_Iio_minimalPeriod (f := σ) (x := x)
    (show i ∈ Set.Iio (minimalPeriod σ x) from hi)
    (show 0 ∈ Set.Iio (minimalPeriod σ x) from periodic_pos σ x) (by simpa using h)
  omega
end Walk
section Swap
variable [Finite α] [DecidableEq α] (σ : Perm α) (a b : α)
abbrev swapR : Perm α := σ * swap a b
omit [Finite α] in
theorem swapR_apply_of_ne {x : α} (ha : x ≠ a) (hb : x ≠ b) : swapR σ a b x = σ x := by
  simp [swapR, Perm.mul_apply, swap_apply_of_ne_of_ne ha hb]
theorem sameCycle_swapR_of_not (h : ¬ σ.SameCycle a b) : (swapR σ a b).SameCycle a b := by
  have hab : a ≠ b := fun e => h (e ▸ Perm.SameCycle.refl σ a)
  set m := minimalPeriod σ b
  have hm := periodic_pos σ b
  have key : ∀ i, 1 ≤ i → i ≤ m → (⇑(swapR σ a b))^[i] a = (⇑σ)^[i] b := by
    intro i h1 h2
    induction i with
    | zero => omega
    | succ i ih =>
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp [swapR]
      · rw [iterate_succ_apply', ih hi (by omega), iterate_succ_apply']
        apply swapR_apply_of_ne
        · intro e
          exact h (Perm.SameCycle.symm (e ▸ sameCycle_iter σ i b))
        · exact iter_ne_of_lt σ hi (by omega)
  have := key m hm le_rfl
  rw [iter_period] at this
  exact ⟨(m : ℤ), by rw [zpow_natCast, ← iter_eq_pow, this]⟩
theorem sameCycle_swapR_iff_join (h : ¬ σ.SameCycle a b) (x y : α) :
    (swapR σ a b).SameCycle x y ↔ joinRel (Perm.SameCycle.setoid σ) a b x y := by
  have hab : a ≠ b := fun e => h (e ▸ Perm.SameCycle.refl σ a)
  have hJ := joinRel_equiv (Perm.SameCycle.setoid σ) a b
  have hS : Equivalence (swapR σ a b).SameCycle :=
    (Perm.SameCycle.setoid (swapR σ a b)).iseqv
  have hab' := sameCycle_swapR_of_not σ a b h
  constructor
  · intro hxy
    apply sameCycle_rec (swapR σ a b) hJ _ hxy
    intro z
    by_cases ha : z = a
    · subst ha
      simp only [swapR, Perm.mul_apply, swap_apply_left]
      exact Or.inr (Or.inl ⟨Perm.SameCycle.refl σ z, (Perm.SameCycle.refl σ b).apply_right⟩)
    by_cases hb : z = b
    · subst hb
      simp only [swapR, Perm.mul_apply, swap_apply_right]
      exact Or.inr (Or.inr ⟨Perm.SameCycle.refl σ z, (Perm.SameCycle.refl σ a).apply_right⟩)
    rw [swapR_apply_of_ne σ a b ha hb]
    exact Or.inl (Perm.SameCycle.refl σ z).apply_right
  ·
    have hstep : ∀ z, (swapR σ a b).SameCycle z (σ z) := by
      intro z
      by_cases ha : z = a
      · subst ha
        have : σ z = swapR σ z b b := by simp [swapR, Perm.mul_apply]
        rw [this]; exact hab'.trans (Perm.SameCycle.refl _ b).apply_right
      by_cases hb : z = b
      · subst hb
        have : σ z = swapR σ a z a := by simp [swapR, Perm.mul_apply]
        rw [this]; exact hab'.symm.trans (Perm.SameCycle.refl _ a).apply_right
      rw [← swapR_apply_of_ne σ a b ha hb]
      exact (Perm.SameCycle.refl _ z).apply_right
    have hsub : ∀ u v, σ.SameCycle u v → (swapR σ a b).SameCycle u v :=
      fun u v huv => sameCycle_rec σ hS hstep huv
    rintro (k | ⟨k1, k2⟩ | ⟨k1, k2⟩)
    · exact hsub _ _ k
    · exact (hsub _ _ k1).trans (hab'.trans (hsub _ _ k2))
    · exact (hsub _ _ k1).trans (hab'.symm.trans (hsub _ _ k2))
theorem ncyc_swapR_merge (h : ¬ σ.SameCycle a b) : ncyc (swapR σ a b) + 1 = ncyc σ := by
  have e : Perm.SameCycle.setoid (swapR σ a b) = joinSetoid (Perm.SameCycle.setoid σ) a b := by
    ext x y
    exact sameCycle_swapR_iff_join σ a b h x y
  unfold ncyc
  rw [e]
  exact card_joinSetoid _ a b h
theorem not_sameCycle_swapR_of (hab : a ≠ b) (h : σ.SameCycle a b) :
    ¬ (swapR σ a b).SameCycle a b := by
  set k := minimalPeriod σ a
  have hk := periodic_pos σ a
  obtain ⟨j, hj⟩ : ∃ j, j < k ∧ (⇑σ)^[j] a = b := by
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    refine ⟨n % k, Nat.mod_lt _ hk, ?_⟩
    rw [iterate_mod_minimalPeriod_eq, iter_eq_pow, hn]
  obtain ⟨hjk, hjb⟩ := hj
  have hj0 : 0 < j := by
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · exact absurd hjb.symm (by simpa using hab.symm)
    · exact h0
  have inj : ∀ p q, p < k → q < k → (⇑σ)^[p] a = (⇑σ)^[q] a → p = q := fun p q hp hq e =>
    iterate_injOn_Iio_minimalPeriod (f := σ) (x := a)
      (show p ∈ Set.Iio k from hp) (show q ∈ Set.Iio k from hq) e
  let P : α → Prop := fun y => y = a ∨ ∃ i, j < i ∧ i < k ∧ y = (⇑σ)^[i] a
  have hstep : ∀ y, P y → P (swapR σ a b y) := by
    rintro y (rfl | ⟨i, hi1, hi2, rfl⟩)
    · have : swapR σ y b y = (⇑σ)^[j + 1] y := by
        simp [swapR, Perm.mul_apply, ← hjb, iterate_succ_apply']
      rw [this]
      by_cases hjk1 : j + 1 = k
      · left; rw [hjk1]; exact iter_period σ y
      · right; exact ⟨j + 1, by omega, by omega, rfl⟩
    · have hne_a : (⇑σ)^[i] a ≠ a := iter_ne_of_lt σ (by omega) hi2
      have hne_b : (⇑σ)^[i] a ≠ b := by
        rw [← hjb]; intro e; have := inj i j hi2 hjk e; omega
      have e2 : σ ((⇑σ)^[i] a) = (⇑σ)^[i + 1] a := (iterate_succ_apply' _ _ _).symm
      rw [swapR_apply_of_ne σ a b hne_a hne_b, e2]
      by_cases hik : i + 1 = k
      · left; rw [hik]; exact iter_period σ a
      · right; exact ⟨i + 1, by omega, by omega, rfl⟩
  have hPb : ¬ P b := by
    rintro (e | ⟨i, hi1, hi2, e⟩)
    · exact hab e.symm
    · rw [← hjb] at e; have := inj j i hjk hi2 e; omega
  intro hsc
  obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
  apply hPb
  rw [← hn]
  clear hn
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih => rw [pow_succ', Perm.mul_apply]; exact hstep _ ih
theorem ncyc_swapR_split (hab : a ≠ b) (h : σ.SameCycle a b) :
    ncyc (swapR σ a b) = ncyc σ + 1 := by
  have h' := not_sameCycle_swapR_of σ a b hab h
  have := ncyc_swapR_merge (swapR σ a b) a b h'
  have e : swapR (swapR σ a b) a b = σ := by simp [swapR, mul_assoc]
  rw [e] at this
  omega
end Swap
end FCT
end

-- FCT.Perm.Euler
section
namespace FCT
open Equiv Function Relation
universe u
variable {α : Type u}
def linkRel (e n f : Perm α) (x y : α) : Prop := y = e x ∨ y = n x ∨ y = f x
def linkSetoid (e n f : Perm α) : Setoid α := ⟨EqvGen (linkRel e n f), EqvGen.is_equivalence _⟩
noncomputable def ncomp (e n f : Perm α) : ℕ := Nat.card (Quotient (linkSetoid e n f))
theorem eqvGen_le {r : α → α → Prop} {S : α → α → Prop} (hS : Equivalence S)
    (h : ∀ x y, r x y → S x y) {x y : α} (hxy : EqvGen r x y) : S x y := by
  induction hxy with
  | rel x y h' => exact h x y h'
  | refl x => exact hS.refl x
  | symm x y _ ih => exact hS.symm ih
  | trans x y z _ _ ih1 ih2 => exact hS.trans ih1 ih2
theorem ncyc_le_card [Finite α] (p : Perm α) : ncyc p ≤ Nat.card α := by
  unfold ncyc
  exact Nat.card_le_card_of_surjective _ (Quotient.mk_surjective)
theorem ncyc_one [Finite α] : ncyc (1 : Perm α) = Nat.card α := by
  unfold ncyc
  apply Nat.card_congr
  refine (Equiv.ofBijective (Quotient.mk _) ⟨?_, Quotient.mk_surjective⟩).symm
  intro x y h
  obtain ⟨i, hi⟩ := Quotient.exact h
  simpa using hi
theorem ncyc_inv [Finite α] (p : Perm α) : ncyc p⁻¹ = ncyc p := by
  unfold ncyc
  congr 2
  ext x y
  exact Perm.sameCycle_inv
theorem ncyc_lt_card_of_ne [Finite α] {p : Perm α} {x : α} (hx : p x ≠ x) :
    ncyc p < Nat.card α := by
  classical
  have := ncyc_swapR_split p x (p x) hx.symm (Perm.SameCycle.refl p x).apply_right
  have := ncyc_le_card (swapR p x (p x))
  omega
section Left
variable [Finite α] [DecidableEq α]
theorem ncyc_swapL_merge (σ : Perm α) (a b : α) (h : ¬ σ.SameCycle a b) :
    ncyc (swap a b * σ) + 1 = ncyc σ := by
  rw [swap_mul_eq_mul_swap]
  apply ncyc_swapR_merge
  intro h'
  apply h
  have := (h'.apply_left).apply_right
  simpa using this
theorem ncyc_swapL_split (σ : Perm α) (a b : α) (hab : a ≠ b) (h : σ.SameCycle a b) :
    ncyc (swap a b * σ) = ncyc σ + 1 := by
  rw [swap_mul_eq_mul_swap]
  apply ncyc_swapR_split
  · simpa using hab
  · have h2 := (Perm.sameCycle_apply_left (f := σ)).2 ((Perm.sameCycle_apply_right (f := σ)).2 h)
    rw [← Perm.sameCycle_inv] at h2 ⊢
    have := (Perm.sameCycle_apply_left (f := σ⁻¹)).2 ((Perm.sameCycle_apply_right (f := σ⁻¹)).2
      (Perm.sameCycle_inv.2 h))
    simpa using this
end Left
section Step
variable [Finite α] [DecidableEq α]
omit [Finite α] in
theorem link_iff_join (e n f : Perm α) (a b : α) (hab : EqvGen (linkRel e n f) a b) (x y : α) :
    EqvGen (linkRel e n f) x y ↔
      joinRel (linkSetoid (e * swap a b) (swap a b * n) f) a b x y := by
  set e' := e * swap a b
  set n' := swap a b * n
  set S := linkSetoid e' n' f
  have hJ := joinRel_equiv S a b
  have hold := (linkSetoid e n f).iseqv
  have newlink : ∀ x y, linkRel e' n' f x y → S x y := fun x y h => EqvGen.rel _ _ h
  have tau : ∀ x, joinRel S a b x (swap a b x) := by
    intro x
    by_cases ha : x = a
    · subst ha; simp only [swap_apply_left]; exact Or.inr (Or.inl ⟨S.refl _, S.refl _⟩)
    by_cases hb : x = b
    · rw [hb, swap_apply_right]; exact Or.inr (Or.inr ⟨S.refl _, S.refl _⟩)
    rw [swap_apply_of_ne_of_ne ha hb]; exact Or.inl (S.refl _)
  have tau' : ∀ x, S x (swap a b x) ∨ True := fun _ => Or.inr trivial
  clear tau'
  constructor
  · intro h
    refine eqvGen_le hJ ?_ h
    rintro x y (rfl | rfl | rfl)
    ·
      have : e x = e' (swap a b x) := by simp [e']
      rw [this]
      exact hJ.trans (tau x) (Or.inl (newlink _ _ (Or.inl rfl)))
    ·
      have : n x = swap a b (n' x) := by simp [n']
      rw [this]
      exact hJ.trans (Or.inl (newlink _ _ (Or.inr (Or.inl rfl)))) (tau _)
    · exact Or.inl (newlink _ _ (Or.inr (Or.inr rfl)))
  ·
    have sub : ∀ x y, S x y → EqvGen (linkRel e n f) x y := by
      intro x y h
      refine eqvGen_le hold ?_ h
      have tauO : ∀ x, EqvGen (linkRel e n f) x (swap a b x) := by
        intro x
        by_cases ha : x = a
        · subst ha; simpa using hab
        by_cases hb : x = b
        · rw [hb, swap_apply_right]; exact hold.symm hab
        rw [swap_apply_of_ne_of_ne ha hb]; exact hold.refl _
      rintro x y (rfl | rfl | rfl)
      · show EqvGen _ x (e (swap a b x))
        exact hold.trans (tauO x) (EqvGen.rel _ _ (Or.inl rfl))
      · show EqvGen _ x (swap a b (n x))
        exact hold.trans (EqvGen.rel _ _ (Or.inr (Or.inl rfl))) (tauO _)
      · exact EqvGen.rel _ _ (Or.inr (Or.inr rfl))
    rintro (k | ⟨k1, k2⟩ | ⟨k1, k2⟩)
    · exact sub _ _ k
    · exact hold.trans (sub _ _ k1) (hold.trans hab (sub _ _ k2))
    · exact hold.trans (sub _ _ k1) (hold.trans (hold.symm hab) (sub _ _ k2))
theorem ncomp_step (e n f : Perm α) (a b : α) (hab : EqvGen (linkRel e n f) a b) :
    ncomp e n f ≤ ncomp (e * swap a b) (swap a b * n) f ∧
    ncomp (e * swap a b) (swap a b * n) f ≤ ncomp e n f + 1 ∧
    ((linkSetoid (e * swap a b) (swap a b * n) f) a b →
      ncomp (e * swap a b) (swap a b * n) f = ncomp e n f) := by
  have e1 : linkSetoid e n f = joinSetoid (linkSetoid (e * swap a b) (swap a b * n) f) a b := by
    ext x y; exact link_iff_join e n f a b hab x y
  unfold ncomp
  rw [e1]
  generalize linkSetoid (e * swap a b) (swap a b * n) f = S
  by_cases h : S a b
  · have e2 : joinSetoid S a b = S := by
      ext x y
      constructor
      · rintro (k | ⟨k1, k2⟩ | ⟨k1, k2⟩)
        · exact k
        · exact S.trans k1 (S.trans h k2)
        · exact S.trans k1 (S.trans (S.symm h) k2)
      · exact fun k => Or.inl k
    rw [e2]; exact ⟨le_rfl, by omega, fun _ => rfl⟩
  · have := card_joinSetoid S a b h
    exact ⟨by omega, by omega, fun h' => absurd h' h⟩
end Step
theorem euler_ineq [Finite α] (e n f : Perm α) (h : n * f * e = 1) :
    ncyc e + ncyc n + ncyc f ≤ Nat.card α + 2 * ncomp e n f := by
  classical
  induction hk : Nat.card α - ncyc e using Nat.strong_induction_on generalizing e n with
  | _ k ih =>
  by_cases he : e = 1
  · subst he
    have hf : f = n⁻¹ := by
      rw [mul_one] at h; exact eq_inv_of_mul_eq_one_right h
    subst hf
    rw [ncyc_one, ncyc_inv]
    have : ncomp 1 n n⁻¹ = ncyc n := by
      unfold ncomp ncyc
      congr 2
      ext x y
      constructor
      · intro hxy
        refine eqvGen_le (Perm.SameCycle.setoid n).iseqv ?_ hxy
        rintro x y (rfl | rfl | rfl)
        · exact Perm.SameCycle.refl _ _
        · exact (Perm.SameCycle.refl _ _).apply_right
        · exact Perm.sameCycle_inv.1 (Perm.SameCycle.refl _ _).apply_right
      · intro hxy
        exact sameCycle_rec n (linkSetoid (1 : Perm α) n n⁻¹).iseqv
          (fun z => EqvGen.rel _ _ (Or.inr (Or.inl rfl))) hxy
    rw [this]; omega
  · obtain ⟨a, ha⟩ : ∃ a, e a ≠ a := by
      by_contra hc; push Not at hc; exact he (Perm.ext hc)
    obtain ⟨c1, c2, c3⟩ := ncomp_step e n f a (e a) (EqvGen.rel _ _ (Or.inl rfl))
    set b := e a
    have hab : a ≠ b := ha.symm
    have hsc : e.SameCycle a b := (Perm.SameCycle.refl e a).apply_right
    have he' := ncyc_swapR_split e a b hab hsc
    have hle := ncyc_le_card (swapR e a b)
    have h' : (swap a b * n) * f * (e * swap a b) = 1 := by
      calc (swap a b * n) * f * (e * swap a b) = swap a b * (n * f * e) * swap a b := by
            simp only [mul_assoc]
        _ = 1 := by rw [h, mul_one, swap_mul_self]
    have IH := ih (Nat.card α - ncyc (e * swap a b)) (by
      have := ncyc_lt_card_of_ne ha; simp only [swapR] at he'; omega) (e * swap a b)
      (swap a b * n) h' rfl
    simp only [swapR] at he'
    by_cases hn : n.SameCycle a b
    · have := ncyc_swapL_split n a b hab hn
      omega
    · have hn' := ncyc_swapL_merge n a b hn
      by_cases hc : (linkSetoid (e * swap a b) (swap a b * n) f) a b
      · have := c3 hc; omega
      · exfalso
        have hnot : ¬ (swap a b * n).SameCycle a b := fun hs =>
          hc (sameCycle_rec _ (linkSetoid _ _ _).iseqv
            (fun z => EqvGen.rel _ _ (Or.inr (Or.inl rfl))) hs)
        have := ncyc_swapL_merge (swap a b * n) a b hnot
        rw [← mul_assoc, swap_mul_self, one_mul] at this
        omega
end FCT
end

-- FCT.MapStep
section
namespace FCT
open Equiv Function Relation
universe u
variable {α : Type u}
theorem linkRel_rot (p q r : Perm α) : linkRel p q r = linkRel q r p := by
  funext x y; apply propext; unfold linkRel; tauto
theorem linkSetoid_rot (p q r : Perm α) : linkSetoid p q r = linkSetoid q r p := by
  ext x y
  show EqvGen (linkRel p q r) x y ↔ EqvGen (linkRel q r p) x y
  rw [linkRel_rot]
theorem ncomp_rot (p q r : Perm α) : ncomp p q r = ncomp q r p := by
  unfold ncomp; rw [linkSetoid_rot]
namespace Map
variable {D : Type u} (M : Map D)
theorem prod_one : M.n * M.f * M.e = 1 := Perm.ext fun x => M.nfe x
theorem components_eq : M.components = ncomp M.e M.n M.f := rfl
theorem orbits_eq (p : Perm D) : orbits p = ncyc p := rfl
theorem euler_le [Finite D] :
    orbits M.e + orbits M.n + orbits M.f ≤ Nat.card D + 2 * M.components :=
  euler_ineq M.e M.n M.f M.prod_one
noncomputable def defect : ℕ :=
  Nat.card D + 2 * M.components - (orbits M.e + orbits M.n + orbits M.f)
theorem planar_iff_defect [Finite D] : M.Planar ↔ M.defect = 0 := by
  have := M.euler_le
  unfold Planar defect; omega
def Conn (x y : D) : Prop := EqvGen M.Link x y
section Accounting
variable [Finite D]
theorem defect_le_of_counts (M' : Map D)
    (hsum : orbits M'.e + orbits M'.n + orbits M'.f + 2 * M.components ≥
      orbits M.e + orbits M.n + orbits M.f + 2 * M'.components) :
    M'.defect ≤ M.defect := by
  have h1 := M.euler_le; have h2 := M'.euler_le
  unfold defect; omega
theorem defect_eq_of_counts (M' : Map D)
    (hsum : orbits M'.e + orbits M'.n + orbits M'.f + 2 * M.components =
      orbits M.e + orbits M.n + orbits M.f + 2 * M'.components) :
    M'.defect = M.defect := by
  have h1 := M.euler_le; have h2 := M'.euler_le
  unfold defect; omega
theorem conn_of_sameCycle_e {x y : D} (h : M.e.SameCycle x y) : M.Conn x y :=
  sameCycle_rec M.e (EqvGen.is_equivalence _) (fun _ => EqvGen.rel _ _ (Or.inl rfl)) h
theorem conn_of_sameCycle_n {x y : D} (h : M.n.SameCycle x y) : M.Conn x y :=
  sameCycle_rec M.n (EqvGen.is_equivalence _) (fun _ => EqvGen.rel _ _ (Or.inr (Or.inl rfl))) h
theorem conn_of_sameCycle_f {x y : D} (h : M.f.SameCycle x y) : M.Conn x y :=
  sameCycle_rec M.f (EqvGen.is_equivalence _) (fun _ => EqvGen.rel _ _ (Or.inr (Or.inr rfl))) h
end Accounting
variable [DecidableEq D] (a b : D)
def stepEN : Map D :=
  ⟨M.e * swap a b, swap a b * M.n, M.f, fun x => by simp [Perm.mul_apply, M.nfe]⟩
def stepNF : Map D :=
  ⟨M.e, M.n * swap a b, swap a b * M.f, fun x => by simp [Perm.mul_apply, M.nfe]⟩
def stepFE : Map D :=
  ⟨swap a b * M.e, M.n, M.f * swap a b, fun x => by simp [Perm.mul_apply, M.nfe]⟩
theorem step_counts [Finite D] (p q r : Perm D) (hab : EqvGen (linkRel p q r) a b) :
    ncomp p q r ≤ ncomp (p * swap a b) (swap a b * q) r ∧
    ncomp (p * swap a b) (swap a b * q) r ≤ ncomp p q r + 1 ∧
    (EqvGen (linkRel (p * swap a b) (swap a b * q) r) a b →
      ncomp (p * swap a b) (swap a b * q) r = ncomp p q r) :=
  ncomp_step p q r a b hab
section Steps
variable [Finite D]
theorem defect_stepEN_le (hab : a ≠ b) (he : M.e.SameCycle a b) (hn : M.n.SameCycle a b) :
    (M.stepEN a b).defect ≤ M.defect := by
  have c := step_counts a b M.e M.n M.f (M.conn_of_sameCycle_e he)
  have h1 := ncyc_swapR_split M.e a b hab he
  have h2 := ncyc_swapL_split M.n a b hab hn
  unfold swapR at h1
  apply defect_le_of_counts M _
  show ncyc (M.e * swap a b) + ncyc (swap a b * M.n) + ncyc M.f + 2 * ncomp M.e M.n M.f ≥
    ncyc M.e + ncyc M.n + ncyc M.f + 2 * ncomp (M.e * swap a b) (swap a b * M.n) M.f
  omega
theorem defect_stepNF_le (hab : a ≠ b) (hn : M.n.SameCycle a b) (hf : M.f.SameCycle a b) :
    (M.stepNF a b).defect ≤ M.defect := by
  have c := step_counts a b M.n M.f M.e
    (by rw [← linkRel_rot]; exact M.conn_of_sameCycle_n hn)
  have h1 := ncyc_swapR_split M.n a b hab hn
  have h2 := ncyc_swapL_split M.f a b hab hf
  unfold swapR at h1
  rw [← ncomp_rot M.e M.n M.f, ← ncomp_rot M.e (M.n * swap a b)] at c
  apply defect_le_of_counts M _
  show ncyc M.e + ncyc (M.n * swap a b) + ncyc (swap a b * M.f) + 2 * ncomp M.e M.n M.f ≥
    ncyc M.e + ncyc M.n + ncyc M.f + 2 * ncomp M.e (M.n * swap a b) (swap a b * M.f)
  omega
theorem defect_stepFE_eq_of_merge_split (hf : ¬ M.f.SameCycle a b) (he : M.e.SameCycle a b)
    (hab : a ≠ b) (hc : (M.stepFE a b).Conn a b) :
    (M.stepFE a b).defect = M.defect := by
  have c := step_counts a b M.f M.e M.n
    (by rw [linkRel_rot]; exact M.conn_of_sameCycle_e he)
  have h1 := ncyc_swapR_merge M.f a b hf
  have h2 := ncyc_swapL_split M.e a b hab he
  unfold swapR at h1
  have hc' : EqvGen (linkRel (M.f * swap a b) (swap a b * M.e) M.n) a b := by
    have : linkRel (M.f * swap a b) (swap a b * M.e) M.n = (M.stepFE a b).Link := by
      rw [linkRel_rot]; rfl
    rw [this]; exact hc
  have c3 := c.2.2 hc'
  rw [ncomp_rot M.f M.e M.n, ncomp_rot (M.f * swap a b)] at c3
  apply defect_eq_of_counts
  show ncyc (swap a b * M.e) + ncyc M.n + ncyc (M.f * swap a b) + 2 * ncomp M.e M.n M.f =
    ncyc M.e + ncyc M.n + ncyc M.f + 2 * ncomp (swap a b * M.e) M.n (M.f * swap a b)
  omega
theorem defect_stepEN_eq_of_split_merge (he : M.e.SameCycle a b) (hn : ¬ M.n.SameCycle a b)
    (hab : a ≠ b) (hc : (M.stepEN a b).Conn a b) :
    (M.stepEN a b).defect = M.defect := by
  have c := step_counts a b M.e M.n M.f (M.conn_of_sameCycle_e he)
  have h1 := ncyc_swapR_split M.e a b hab he
  have h2 := ncyc_swapL_merge M.n a b hn
  unfold swapR at h1
  have c3 := c.2.2 hc
  apply defect_eq_of_counts
  show ncyc (M.e * swap a b) + ncyc (swap a b * M.n) + ncyc M.f + 2 * ncomp M.e M.n M.f =
    ncyc M.e + ncyc M.n + ncyc M.f + 2 * ncomp (M.e * swap a b) (swap a b * M.n) M.f
  omega
end Steps
end Map
end FCT
end

-- FCT.Restrict
section
namespace FCT
open Equiv Relation
universe u
variable {α : Type u}
section Split
variable (s : Setoid α) (P : α → Prop) [DecidablePred P]
noncomputable def quotSplit (hP : ∀ x y, s x y → (P x ↔ P y)) :
    Quotient s ≃ Quotient (s.comap (Subtype.val : {x // P x} → α)) ⊕
      Quotient (s.comap (Subtype.val : {x // ¬ P x} → α)) where
  toFun := Quotient.lift
    (fun x => if h : P x then Sum.inl (Quotient.mk _ ⟨x, h⟩) else Sum.inr (Quotient.mk _ ⟨x, h⟩))
    (by
      intro x y hxy
      by_cases hx : P x
      · have hy : P y := (hP x y hxy).1 hx
        simp only [hx, hy, dite_true]
        exact congrArg Sum.inl (Quotient.sound ((Setoid.comap_rel _ _ _ _).2 hxy))
      · have hy : ¬ P y := fun hy => hx ((hP x y hxy).2 hy)
        simp only [hx, hy, dite_false]
        exact congrArg Sum.inr (Quotient.sound ((Setoid.comap_rel _ _ _ _).2 hxy)))
  invFun := Sum.elim
    (Quotient.lift (fun x => Quotient.mk s x.1) (fun x y h => Quotient.sound h))
    (Quotient.lift (fun x => Quotient.mk s x.1) (fun x y h => Quotient.sound h))
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with | h x => ?_
    by_cases hx : P x
    · simp [hx]
    · simp [hx]
  right_inv := by
    rintro (q | q)
    · induction q using Quotient.inductionOn with | h x => ?_
      simp [x.2]
    · induction q using Quotient.inductionOn with | h x => ?_
      simp [x.2]
theorem card_quot_split [Finite α] (hP : ∀ x y, s x y → (P x ↔ P y)) :
    Nat.card (Quotient s) = Nat.card (Quotient (s.comap (Subtype.val : {x // P x} → α))) +
      Nat.card (Quotient (s.comap (Subtype.val : {x // ¬ P x} → α))) := by
  rw [Nat.card_congr (quotSplit s P hP), Nat.card_sum]
end Split
section PermSplit
variable [Finite α] (p : Perm α) (P : α → Prop) [DecidablePred P]
theorem ncyc_split (h : ∀ x, P (p x) ↔ P x) :
    ncyc p = ncyc (p.subtypePerm h) +
      ncyc (p.subtypePerm (p := fun x => ¬ P x) (fun x => not_congr (h x))) := by
  have hP : ∀ x y, (Perm.SameCycle.setoid p) x y → (P x ↔ P y) := by
    intro x y hxy
    exact sameCycle_rec p (R := fun x y : α => P x ↔ P y) ⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩
      (fun z => (h z).symm) hxy
  unfold ncyc
  rw [card_quot_split _ P hP]
  have e1 : (Perm.SameCycle.setoid p).comap (Subtype.val : {x // P x} → α) =
      Perm.SameCycle.setoid (p.subtypePerm h) := by
    ext x y; exact Perm.sameCycle_subtypePerm.symm
  have e2 : (Perm.SameCycle.setoid p).comap (Subtype.val : {x // ¬ P x} → α) =
      Perm.SameCycle.setoid (p.subtypePerm (p := fun x => ¬ P x) (fun x => not_congr (h x))) := by
    ext x y; exact Perm.sameCycle_subtypePerm.symm
  rw [e1, e2]
end PermSplit
namespace Map
variable {D : Type u} (M : Map D) (P : D → Prop)
structure Invariant : Prop where
  e : ∀ x, P (M.e x) ↔ P x
  n : ∀ x, P (M.n x) ↔ P x
  f : ∀ x, P (M.f x) ↔ P x
variable {M P}
def restrict (h : M.Invariant P) : Map {x // P x} :=
  ⟨M.e.subtypePerm h.e, M.n.subtypePerm h.n, M.f.subtypePerm h.f,
    fun x => Subtype.ext (by simp [M.nfe])⟩
theorem Invariant.compl (h : M.Invariant P) : M.Invariant (fun x => ¬ P x) :=
  ⟨fun x => not_congr (h.e x), fun x => not_congr (h.n x), fun x => not_congr (h.f x)⟩
theorem conn_restrict_iff (h : M.Invariant P) (x y : {x // P x}) :
    EqvGen (M.restrict h).Link x y ↔ EqvGen M.Link x.1 y.1 := by
  constructor
  · intro hxy
    induction hxy with
    | rel x y hl =>
      apply EqvGen.rel
      rcases hl with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    | refl x => exact EqvGen.refl _
    | symm x y _ ih => exact EqvGen.symm _ _ ih
    | trans x y z _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2
  · have hiff : ∀ u v, EqvGen M.Link u v → (P u ↔ P v) := by
      intro u v huv
      refine eqvGen_le (S := fun x y : D => P x ↔ P y) ⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩ ?_ huv
      rintro u v (rfl | rfl | rfl)
      · exact (h.e u).symm
      · exact (h.n u).symm
      · exact (h.f u).symm
    suffices H : ∀ u v, EqvGen M.Link u v → ∀ (hu : P u) (hv : P v),
        EqvGen (M.restrict h).Link ⟨u, hu⟩ ⟨v, hv⟩ from fun hxy => H _ _ hxy x.2 y.2
    intro u v huv
    induction huv with
    | rel u v hl =>
      intro hu hv
      rcases hl with rfl | rfl | rfl
      · exact EqvGen.rel _ _ (Or.inl rfl)
      · exact EqvGen.rel _ _ (Or.inr (Or.inl rfl))
      · exact EqvGen.rel _ _ (Or.inr (Or.inr rfl))
    | refl u => exact fun _ _ => EqvGen.refl _
    | symm u v _ ih => exact fun hv hu => EqvGen.symm _ _ (ih hu hv)
    | trans u v w huv _ ih1 ih2 =>
      intro hu hw
      have hv : P v := (hiff u v huv).1 hu
      exact EqvGen.trans _ _ _ (ih1 hu hv) (ih2 hv hw)
theorem conn_iff_of_invariant (h : M.Invariant P) {u v : D} (huv : EqvGen M.Link u v) :
    P u ↔ P v := by
  refine eqvGen_le (S := fun x y : D => P x ↔ P y) ⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩ ?_ huv
  rintro u v (rfl | rfl | rfl)
  · exact (h.e u).symm
  · exact (h.n u).symm
  · exact (h.f u).symm
variable [DecidablePred P]
theorem components_split [Finite D] (h : M.Invariant P) :
    M.components = (M.restrict h).components + (M.restrict h.compl).components := by
  unfold components
  have hP : ∀ x y, (⟨EqvGen M.Link, EqvGen.is_equivalence _⟩ : Setoid D) x y → (P x ↔ P y) :=
    fun x y hxy => conn_iff_of_invariant h hxy
  rw [card_quot_split _ P hP]
  have e1 : (⟨EqvGen M.Link, EqvGen.is_equivalence _⟩ : Setoid D).comap
      (Subtype.val : {x // P x} → D) =
      ⟨EqvGen (M.restrict h).Link, EqvGen.is_equivalence _⟩ := by
    ext x y; exact (conn_restrict_iff h x y).symm
  have e2 : (⟨EqvGen M.Link, EqvGen.is_equivalence _⟩ : Setoid D).comap
      (Subtype.val : {x // ¬ P x} → D) =
      ⟨EqvGen (M.restrict h.compl).Link, EqvGen.is_equivalence _⟩ := by
    ext x y; exact (conn_restrict_iff h.compl x y).symm
  rw [e1, e2]
theorem orbits_split [Finite D] (h : M.Invariant P) :
    orbits M.e = orbits (M.restrict h).e + orbits (M.restrict h.compl).e ∧
    orbits M.n = orbits (M.restrict h).n + orbits (M.restrict h.compl).n ∧
    orbits M.f = orbits (M.restrict h).f + orbits (M.restrict h.compl).f :=
  ⟨ncyc_split M.e P h.e, ncyc_split M.n P h.n, ncyc_split M.f P h.f⟩
theorem card_split [Finite D] :
    Nat.card D = Nat.card {x // P x} + Nat.card {x // ¬ P x} := by
  rw [← Nat.card_sum]; exact Nat.card_congr (Equiv.sumCompl P).symm
theorem defect_split [Finite D] (h : M.Invariant P) :
    M.defect = (M.restrict h).defect + (M.restrict h.compl).defect := by
  have h0 := M.euler_le
  have h1 := (M.restrict h).euler_le
  have h2 := (M.restrict h.compl).euler_le
  have hc := components_split h
  obtain ⟨oe, on, of⟩ := orbits_split h
  have hd := card_split (D := D) (P := P)
  unfold defect
  omega
theorem defect_of_isolated [Finite D] (hiso : ∀ x, M.e x = x ∧ M.n x = x ∧ M.f x = x) :
    M.defect = 0 := by
  have he : M.e = 1 := Perm.ext fun x => (hiso x).1
  have hn : M.n = 1 := Perm.ext fun x => (hiso x).2.1
  have hf : M.f = 1 := Perm.ext fun x => (hiso x).2.2
  have hc : M.components = Nat.card D := by
    unfold components
    apply Nat.card_congr
    refine (Equiv.ofBijective (Quotient.mk _) ⟨?_, Quotient.mk_surjective⟩).symm
    intro x y hxy
    have := Quotient.exact hxy
    refine eqvGen_le (S := Eq) ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ ?_ this
    rintro u v (rfl | rfl | rfl)
    · exact ((hiso u).1).symm
    · exact ((hiso u).2.1).symm
    · exact ((hiso u).2.2).symm
  unfold defect
  rw [he, hn, hf, hc, orbits_eq, ncyc_one]
  omega
theorem defect_drop_isolated [Finite D] (h : M.Invariant P)
    (hiso : ∀ x, ¬ P x → M.e x = x ∧ M.n x = x ∧ M.f x = x) :
    (M.restrict h).defect = M.defect := by
  have := (M.restrict h.compl).defect_of_isolated (fun x => by
    have := hiso x.1 x.2
    exact ⟨Subtype.ext this.1, Subtype.ext this.2.1, Subtype.ext this.2.2⟩)
  rw [defect_split h]; omega
end Map
end FCT
end

-- FCT.EdgeOps
section
namespace FCT
open Equiv Function Relation
universe u
namespace Map
variable {D : Type u} [DecidableEq D] (M : Map D)
def isoNF (x : D) : Map D :=
  if M.n x = x then M else M.stepNF x (M.n⁻¹ x)
theorem isoNF_e (x : D) : (M.isoNF x).e = M.e := by
  unfold isoNF; split_ifs <;> rfl
theorem f_eq_inv_n_of_e {x : D} (hx : M.e x = x) : M.f x = M.n⁻¹ x := by
  apply M.n.injective
  have h0 : M.n (M.n⁻¹ x) = x := by simp
  rw [h0]
  have := M.nfe x
  rwa [hx] at this
variable [Finite D]
theorem defect_isoNF_le {x : D} (hx : M.e x = x) : (M.isoNF x).defect ≤ M.defect := by
  unfold isoNF
  split_ifs with h
  · exact le_rfl
  · apply defect_stepNF_le
    · intro e; apply h; conv_lhs => rw [e]
      simp
    · exact ⟨-1, by simp⟩
    · rw [← M.f_eq_inv_n_of_e hx]
      exact (Perm.SameCycle.refl _ _).apply_right
end Map
namespace Map
variable {D : Type u} [DecidableEq D] (M : Map D)
def contractIso (x : D) : Map D :=
  ((M.stepEN x (M.e x)).isoNF x).isoNF (M.e x)
omit [DecidableEq D] in
theorem invariant_of_iso {M' : Map D} (P : D → Prop)
    (hiso : ∀ z, ¬ P z → M'.e z = z ∧ M'.n z = z ∧ M'.f z = z) : M'.Invariant P := by
  have key : ∀ p : Perm D, (∀ z, ¬ P z → p z = z) → ∀ z, P (p z) ↔ P z := by
    intro p hp z
    constructor
    · intro h; by_contra hz; rw [hp z hz] at h; exact hz h
    · intro h; by_contra hz
      have := hp _ hz
      exact (by rw [p.injective this] at hz; exact hz h)
  exact ⟨key _ fun z hz => (hiso z hz).1, key _ fun z hz => (hiso z hz).2.1,
    key _ fun z hz => (hiso z hz).2.2⟩
variable [Finite D]
end Map
end FCT
end

-- FCT.Perm.Merge
section
namespace FCT
open Equiv Function
universe u
variable {α : Type u} [Finite α] [DecidableEq α]
theorem sameCycle_swapL_iff_join (σ : Perm α) (a b : α) (h : ¬ σ.SameCycle a b) (x y : α) :
    (swap a b * σ).SameCycle x y ↔ joinRel (Perm.SameCycle.setoid σ) a b x y := by
  have e : swap a b * σ = σ * swap (σ⁻¹ a) (σ⁻¹ b) := swap_mul_eq_mul_swap σ a b
  have h' : ¬ σ.SameCycle (σ⁻¹ a) (σ⁻¹ b) := by
    intro h2; apply h
    have := (Perm.sameCycle_apply_left.2 (Perm.sameCycle_apply_right.2 h2))
    simpa using this
  rw [e, show σ * swap (σ⁻¹ a) (σ⁻¹ b) = swapR σ (σ⁻¹ a) (σ⁻¹ b) from rfl,
    sameCycle_swapR_iff_join σ _ _ h']
  unfold joinRel
  have ha : σ.SameCycle a (σ⁻¹ a) := by simpa using (Perm.SameCycle.refl σ (σ⁻¹ a)).apply_left
  have hb : σ.SameCycle b (σ⁻¹ b) := by simpa using (Perm.SameCycle.refl σ (σ⁻¹ b)).apply_left
  show _ ∨ _ ∨ _ ↔ _ ∨ _ ∨ _
  constructor
  · rintro (k | ⟨k1, k2⟩ | ⟨k1, k2⟩)
    · exact Or.inl k
    · exact Or.inr (Or.inl ⟨k1.trans ha.symm, hb.trans k2⟩)
    · exact Or.inr (Or.inr ⟨k1.trans hb.symm, ha.trans k2⟩)
  · rintro (k | ⟨k1, k2⟩ | ⟨k1, k2⟩)
    · exact Or.inl k
    · exact Or.inr (Or.inl ⟨k1.trans ha, hb.symm.trans k2⟩)
    · exact Or.inr (Or.inr ⟨k1.trans hb, ha.symm.trans k2⟩)
theorem not_sameCycle_swapL (σ : Perm α) {a b : α} (hab : a ≠ b) (h : σ.SameCycle a b) :
    ¬ (swap a b * σ).SameCycle a b := by
  intro h2
  have c1 := ncyc_swapL_split σ a b hab h
  have c2 := ncyc_swapL_split (swap a b * σ) a b hab h2
  rw [← mul_assoc, swap_mul_self, one_mul] at c2
  omega
theorem sameCycle_swapL_of (σ : Perm α) (a b : α) (h : ¬ σ.SameCycle a b) {x y : α}
    (hxy : σ.SameCycle x y) : (swap a b * σ).SameCycle x y :=
  (sameCycle_swapL_iff_join σ a b h x y).2 (Or.inl hxy)
theorem sameCycle_of_swapL_split (σ : Perm α) (a b : α) (hab : a ≠ b) (h : σ.SameCycle a b)
    {x y : α} (hxy : (swap a b * σ).SameCycle x y) : σ.SameCycle x y := by
  have hs := not_sameCycle_swapL σ hab h
  have e : swap a b * (swap a b * σ) = σ := by rw [← mul_assoc, swap_mul_self, one_mul]
  have := sameCycle_swapL_of (swap a b * σ) a b hs hxy
  rwa [e] at this
theorem sameCycle_swapL_split_cases (σ : Perm α) {a b z : α} (hab : a ≠ b) (h : σ.SameCycle a b)
    (hz : σ.SameCycle a z) :
    (swap a b * σ).SameCycle a z ∨ (swap a b * σ).SameCycle b z := by
  have hs := not_sameCycle_swapL σ hab h
  have e : swap a b * (swap a b * σ) = σ := by rw [← mul_assoc, swap_mul_self, one_mul]
  have := (sameCycle_swapL_iff_join (swap a b * σ) a b hs a z).1 (by rwa [e])
  rcases this with k | ⟨_, k2⟩ | ⟨k1, _⟩
  · exact Or.inl k
  · exact Or.inr k2
  · exact absurd k1 hs
omit [Finite α] [DecidableEq α] in
theorem iter_agree (σ σ' : Perm α) (w : α) (k : ℕ)
    (h : ∀ i < k, σ' ((⇑σ)^[i] w) = σ ((⇑σ)^[i] w)) :
    ∀ i ≤ k, (⇑σ')^[i] w = (⇑σ)^[i] w := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih (by omega), h i (by omega)]
omit [DecidableEq α] in
theorem sameCycle_of_agree (σ σ' : Perm α) (a : α) (h : ∀ z, σ.SameCycle a z → σ' z = σ z)
    {w : α} (hw : σ.SameCycle a w) : σ'.SameCycle a w := by
  obtain ⟨k, hk⟩ := hw.exists_nat_pow_eq
  rw [← hk, ← iter_eq_pow]
  rw [← iter_agree σ σ' a k (fun i _ => h _ (sameCycle_iter σ i a)) k le_rfl, iter_eq_pow]
  exact ⟨k, by simp⟩
end FCT
end

-- FCT.Kempe
section
namespace FCT
open Equiv Function Relation
universe u
section RightSplit
variable {α : Type u} [Finite α] [DecidableEq α]
theorem sameCycle_swapR_split_cases (σ : Perm α) {a b z : α} (hab : a ≠ b)
    (h : σ.SameCycle a b) (hz : σ.SameCycle a z) :
    (σ * swap a b).SameCycle a z ∨ (σ * swap a b).SameCycle b z := by
  have hs := not_sameCycle_swapR_of σ a b hab h
  have e : swapR (swapR σ a b) a b = σ := by simp [swapR, mul_assoc]
  have := (sameCycle_swapR_iff_join (swapR σ a b) a b hs a z).1 (by rwa [e])
  rcases this with k | ⟨_, k2⟩ | ⟨k1, _⟩
  · exact Or.inl k
  · exact Or.inr k2
  · exact absurd k1 hs
end RightSplit
namespace Map
variable {D : Type u} [DecidableEq D] [Finite D]
theorem no_node_face (M : Map D) (hM : M.Planar) {a b c d : D} (hab : a ≠ b)
    (hn : M.n.SameCycle a b) (hc : M.n.SameCycle a c) (hd : M.n.SameCycle a d)
    (hf : M.f.SameCycle a b) (hcd : M.f.SameCycle c d) (hac : ¬ M.f.SameCycle a c)
    (hsep : ¬ (M.n * swap a b).SameCycle c d) : False := by
  set M1 := M.stepNF a b with hM1
  have hn1 : M1.n = M.n * swap a b := rfl
  have hf1 : M1.f = swap a b * M.f := rfl
  have hcd1 : M1.f.SameCycle c d := by
    refine sameCycle_of_agree M.f M1.f c (fun z hz => ?_) hcd
    rw [hf1, Perm.mul_apply]
    apply swap_apply_of_ne_of_ne
    · intro e; apply hac
      have h0 : M.f.SameCycle z (M.f z) := (Perm.SameCycle.refl _ z).apply_right
      rw [e] at h0; exact (hz.trans h0).symm
    · intro e; apply hac
      have h0 : M.f.SameCycle z (M.f z) := (Perm.SameCycle.refl _ z).apply_right
      rw [e] at h0; exact hf.trans (hz.trans h0).symm
  have hab1 : M1.Conn a b := by
    have hcc := M1.conn_of_sameCycle_f hcd1
    rcases sameCycle_swapR_split_cases M.n hab hn hc with hc' | hc' <;>
    rcases sameCycle_swapR_split_cases M.n hab hn hd with hd' | hd'
    · exact absurd (hc'.symm.trans hd') hsep
    · rw [← hn1] at hc' hd'
      exact EqvGen.trans _ _ _ (EqvGen.trans _ _ _ (M1.conn_of_sameCycle_n hc') hcc)
        (EqvGen.symm _ _ (M1.conn_of_sameCycle_n hd'))
    · rw [← hn1] at hc' hd'
      exact EqvGen.symm _ _ (EqvGen.trans _ _ _ (EqvGen.trans _ _ _
        (M1.conn_of_sameCycle_n hc') hcc) (EqvGen.symm _ _ (M1.conn_of_sameCycle_n hd')))
    · exact absurd (hc'.symm.trans hd') hsep
  have c := step_counts a b M.n M.f M.e
    (by rw [← linkRel_rot]; exact M.conn_of_sameCycle_n hn)
  have hab1' : EqvGen (linkRel (M.n * swap a b) (swap a b * M.f) M.e) a b := by
    have : linkRel (M.n * swap a b) (swap a b * M.f) M.e = M1.Link := by
      rw [← linkRel_rot]; rfl
    rw [this]; exact hab1
  have c3 := c.2.2 hab1'
  rw [← ncomp_rot M.e M.n M.f, ← ncomp_rot M.e (M.n * swap a b)] at c3
  have h1 := ncyc_swapR_split M.n a b hab hn
  have h2 := ncyc_swapL_split M.f a b hab hf
  unfold swapR at h1
  have h3 := M1.euler_le
  have h4 : orbits M.e + orbits M.n + orbits M.f = Nat.card D + 2 * M.components := hM.symm
  change ncyc M.e + ncyc (M.n * swap a b) + ncyc (swap a b * M.f) ≤
    Nat.card D + 2 * ncomp M.e (M.n * swap a b) (swap a b * M.f) at h3
  change ncyc M.e + ncyc M.n + ncyc M.f = Nat.card D + 2 * ncomp M.e M.n M.f at h4
  omega
def KLink (M : Map D) (C : D → Prop) (u v : D) : Prop := v = M.f u ∨ (C u ∧ v = M.e u)
def Kempe (M : Map D) (C : D → Prop) : D → D → Prop := EqvGen (M.KLink C)
omit [DecidableEq D] [Finite D] in
theorem kempe_equiv (M : Map D) (C : D → Prop) : Equivalence (M.Kempe C) :=
  EqvGen.is_equivalence _
omit [DecidableEq D] in
theorem kempe_of_face (M : Map D) (C : D → Prop) {x y : D} (h : M.f.SameCycle x y) :
    M.Kempe C x y :=
  sameCycle_rec M.f (kempe_equiv M C) (fun _ => EqvGen.rel _ _ (Or.inl rfl)) h
structure MergeInv (M : Map D) (C : D → Prop) (N : Map D) : Prop where
  n_eq : N.n = M.n
  planar : N.Planar
  sub : ∀ x y, N.f.SameCycle x y → M.Kempe C x y
  sup : ∀ x y, M.f.SameCycle x y → N.f.SameCycle x y
  edge : ∀ u, C u → N.e u = M.e u ∨ N.f.SameCycle u (M.e u)
theorem faces_merge (M : Map D) (hM : M.Planar) (hp : M.Plain) (C : D → Prop) :
    ∃ N : Map D, N.n = M.n ∧ N.Planar ∧ ∀ x y, N.f.SameCycle x y ↔ M.Kempe C x y := by
  classical
  suffices H : ∀ k (N : Map D), ncyc N.f = k → MergeInv M C N →
      ∃ N : Map D, N.n = M.n ∧ N.Planar ∧ ∀ x y, N.f.SameCycle x y ↔ M.Kempe C x y from
    H _ M rfl ⟨rfl, hM, fun x y h => kempe_of_face M C h, fun _ _ h => h, fun _ _ => Or.inl rfl⟩
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro N hk I
  by_cases hex : ∃ z, C z ∧ ¬ N.f.SameCycle z (M.e z)
  · obtain ⟨z, hCz, hzf⟩ := hex
    set w := M.e z with hw
    have hNe : N.e z = w := (I.edge z hCz).resolve_right hzf
    have hzw : z ≠ w := fun e => (hp z).2 (by rw [← hw, ← e])
    have hwz : M.e w = z := (hp z).1
    set N' := N.stepFE z w with hN'
    have hf' : N'.f = swapR N.f z w := rfl
    have he' : N'.e = swap z w * N.e := rfl
    have hjoin : ∀ x y, N'.f.SameCycle x y ↔ joinRel (Perm.SameCycle.setoid N.f) z w x y :=
      fun x y => by rw [hf']; exact sameCycle_swapR_iff_join N.f z w hzf x y
    have hzw' : N'.f.SameCycle z w := by rw [hf']; exact sameCycle_swapR_of_not N.f z w hzf
    have hplan : N'.Planar := by
      have hP := I.planar
      rw [planar_iff_defect] at hP ⊢
      rw [← hP]
      apply defect_stepFE_eq_of_merge_split N z w hzf
        (by rw [← hNe]; exact (Perm.SameCycle.refl _ z).apply_right) hzw
      exact N'.conn_of_sameCycle_f hzw'
    have hcnt : ncyc N'.f + 1 = ncyc N.f := by rw [hf']; exact ncyc_swapR_merge N.f z w hzf
    have hKzw : M.Kempe C z w := EqvGen.rel _ _ (Or.inr ⟨hCz, rfl⟩)
    refine ih (ncyc N'.f) (by omega) N' rfl ⟨I.n_eq, hplan, ?_, ?_, ?_⟩
    · intro x y h
      rcases (hjoin x y).1 h with k | ⟨k1, k2⟩ | ⟨k1, k2⟩
      · exact I.sub x y k
      · exact (kempe_equiv M C).trans (I.sub x z k1)
          ((kempe_equiv M C).trans hKzw (I.sub w y k2))
      · exact (kempe_equiv M C).trans (I.sub x w k1)
          ((kempe_equiv M C).trans ((kempe_equiv M C).symm hKzw) (I.sub z y k2))
    · intro x y h; exact (hjoin x y).2 (Or.inl (I.sup x y h))
    · intro u hu
      by_cases huz : u = z
      · subst huz; exact Or.inr hzw'
      by_cases huw : u = w
      · subst huw; rw [hwz]; exact Or.inr hzw'.symm
      rcases I.edge u hu with h | h
      · left
        rw [he', Perm.mul_apply, h]
        apply swap_apply_of_ne_of_ne
        · intro e; apply huw; rw [hw, ← e, (hp u).1]
        · intro e; apply huz; rw [← (hp u).1, e, hwz]
      · exact Or.inr ((hjoin _ _).2 (Or.inl h))
  · push Not at hex
    refine ⟨N, I.n_eq, I.planar, fun x y => ⟨I.sub x y, fun h => ?_⟩⟩
    refine eqvGen_le (Perm.SameCycle.setoid N.f).iseqv ?_ h
    rintro u v (rfl | ⟨hu, rfl⟩)
    · exact I.sup _ _ (Perm.SameCycle.refl _ u).apply_right
    · exact hex u hu
theorem kempe_no_cross (M : Map D) (hM : M.Planar) (hp : M.Plain) (C : D → Prop)
    {a b c d : D} (hn : M.n.SameCycle a b) (hc : M.n.SameCycle a c) (hd : M.n.SameCycle a d)
    (hsep : ¬ (M.n * swap a b).SameCycle c d) (hab : M.Kempe C a b) (hcd : M.Kempe C c d) :
    M.Kempe C a c := by
  obtain ⟨N, hNn, hNp, hNf⟩ := faces_merge M hM hp C
  by_contra hac
  have hne : a ≠ b := by
    rintro rfl; apply hsep; rw [show M.n * swap a a = M.n by ext; simp]
    exact hc.symm.trans hd
  rw [← hNn] at hn hc hd hsep
  exact no_node_face N hNp hne hn hc hd ((hNf a b).2 hab) ((hNf c d).2 hcd)
    (fun h => hac ((hNf a c).1 h)) hsep
def CDart (M : Map D) (κ : D → Fin 4) (c : Fin 4) (z : D) : Prop := κ z ^^^ κ (M.e z) = c
def switch (κ : D → Fin 4) (c : Fin 4) (S : D → Prop) [DecidablePred S] (z : D) : Fin 4 :=
  if S z then κ z ^^^ c else κ z
theorem xor_cancel_iff : ∀ x y c : Fin 4, x ^^^ c = y ^^^ c ↔ x = y := by decide
theorem xor_eq_iff : ∀ x y c : Fin 4, x ^^^ c = y ↔ x ^^^ y = c := by decide
theorem xor_comm4 : ∀ x y : Fin 4, x ^^^ y = y ^^^ x := by decide
omit [DecidableEq D] [Finite D] in
theorem coloring_switch (M : Map D) (hp : M.Plain) {κ : D → Fin 4} (hκ : M.Coloring κ)
    (c : Fin 4) (S : D → Prop) [DecidablePred S]
    (hS : ∀ u v, M.Kempe (M.CDart κ c) u v → (S u ↔ S v)) :
    M.Coloring (switch κ c S) := by
  intro x
  have hf : S x ↔ S (M.f x) := hS _ _ (EqvGen.rel _ _ (Or.inl rfl))
  have hex : M.e (M.e x) = x := (hp x).1
  refine ⟨?_, ?_⟩
  · unfold switch; rw [(hκ x).1]; simp only [← hf]
  · have hne := (hκ x).2
    unfold switch
    by_cases h1 : S x <;> by_cases h2 : S (M.e x) <;> simp only [h1, h2, ite_true, ite_false]
    · rwa [Ne, xor_cancel_iff]
    · intro e; apply h2; rw [← hS _ _ (EqvGen.rel _ _ (Or.inr ⟨?_, rfl⟩))]; exact h1
      show κ x ^^^ κ (M.e x) = c; rw [← xor_eq_iff]; exact e.symm
    · intro e; apply h1
      have hl : M.KLink (M.CDart κ c) (M.e x) x := by
        refine Or.inr ⟨?_, hex.symm⟩
        show κ (M.e x) ^^^ κ (M.e (M.e x)) = c
        rw [hex, ← xor_eq_iff]; exact e
      exact (hS _ _ (EqvGen.rel _ _ hl)).1 h2
    · exact hne
end Map
end FCT
end

-- FCT.KempeRing
section
namespace FCT
open Equiv Function Relation
universe u
section Index
variable {α : Type u} [Finite α] [DecidableEq α] (σ : Perm α) (x : α)
omit [Finite α] [DecidableEq α] in
theorem iter_inj {s t : ℕ} (hs : s < minimalPeriod σ x) (ht : t < minimalPeriod σ x)
    (h : (⇑σ)^[s] x = (⇑σ)^[t] x) : s = t :=
  iterate_injOn_Iio_minimalPeriod (f := σ) (x := x) (show s ∈ Set.Iio _ from hs)
    (show t ∈ Set.Iio _ from ht) h
theorem sep_index {i j l m : ℕ} (hij : i < j) (hjl : j < l) (hlm : l < m)
    (hm : m < minimalPeriod σ x) :
    ¬ (σ * swap ((⇑σ)^[i] x) ((⇑σ)^[l] x)).SameCycle ((⇑σ)^[j] x) ((⇑σ)^[m] x) := by
  set k := minimalPeriod σ x
  set a := (⇑σ)^[i] x
  set b := (⇑σ)^[l] x
  set τ := σ * swap a b
  let P : α → Prop := fun z => ∃ t, i < t ∧ t ≤ l ∧ z = (⇑σ)^[t] x
  have hsucc : ∀ t, σ ((⇑σ)^[t] x) = (⇑σ)^[t + 1] x := fun t => (iterate_succ_apply' _ _ _).symm
  have hfwd : ∀ z, P z → P (τ z) := by
    rintro z ⟨t, h1, h2, rfl⟩
    rcases Nat.lt_or_ge t l with htl | htl
    · have hza : (⇑σ)^[t] x ≠ a := fun e => by have := iter_inj σ x (by omega) (by omega) e; omega
      have hzb : (⇑σ)^[t] x ≠ b := fun e => by have := iter_inj σ x (by omega) (by omega) e; omega
      refine ⟨t + 1, by omega, by omega, ?_⟩
      show σ (swap a b _) = _
      rw [swap_apply_of_ne_of_ne hza hzb, hsucc]
    · have : t = l := by omega
      subst this
      refine ⟨i + 1, by omega, by omega, ?_⟩
      show σ (swap a b b) = _
      rw [swap_apply_right, hsucc]
  have hbwd : ∀ z, ¬ P z → ¬ P (τ z) := by
    intro z hz ⟨t, h1, h2, ht⟩
    by_cases hza : z = a
    · have : τ z = (⇑σ)^[l + 1] x := by
        show σ (swap a b z) = _; rw [hza, swap_apply_left, hsucc]
      rw [this] at ht
      have := iter_inj σ x (by omega) (by omega) ht; omega
    by_cases hzb : z = b
    · exact hz ⟨l, by omega, le_rfl, hzb⟩
    have hτ : τ z = σ z := by show σ (swap a b z) = _; rw [swap_apply_of_ne_of_ne hza hzb]
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    rw [hτ, ← hsucc] at ht
    have hz' := σ.injective ht
    rcases Nat.lt_or_ge i t' with h3 | h3
    · exact hz ⟨t', h3, by omega, hz'⟩
    · have : t' = i := by omega
      subst this; exact hza hz'
  have hR : Equivalence (fun u v : α => P u ↔ P v) := ⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩
  have hstep : ∀ z, P z ↔ P (τ z) := fun z =>
    ⟨hfwd z, fun h => by_contra fun h' => hbwd z h' h⟩
  intro hsc
  have := (sameCycle_rec τ hR hstep hsc).1 ⟨j, hij, hjl.le, rfl⟩
  obtain ⟨t, h1, h2, ht⟩ := this
  have := iter_inj σ x hm (by omega) ht
  omega
end Index
namespace Map
variable {D : Type u} [DecidableEq D] [Finite D]
def rd (M : Map D) (r : D) (i : ℕ) : D := (⇑M.n)^[i] r
def RingLink (M : Map D) (κ : D → Fin 4) (c : Fin 4) (r : D) (i j : ℕ) : Prop :=
  M.Kempe (M.CDart κ c) (M.rd r i) (M.rd r j)
omit [DecidableEq D] [Finite D] in
theorem ringLink_equiv (M : Map D) (κ : D → Fin 4) (c : Fin 4) (r : D) :
    Equivalence (M.RingLink κ c r) :=
  ⟨fun _ => (kempe_equiv _ _).refl _, fun h => (kempe_equiv _ _).symm h,
    fun h1 h2 => (kempe_equiv _ _).trans h1 h2⟩
omit [DecidableEq D] [Finite D] in
theorem f_e_eq (M : Map D) (x : D) : M.f (M.e x) = M.n.symm x := by
  apply M.n.injective; rw [M.nfe]; simp
omit [DecidableEq D] [Finite D] in
theorem ringLink_edge (M : Map D) {κ : D → Fin 4} (hκ : M.Coloring κ) (c : Fin 4) (r : D)
    (i : ℕ) (h : κ (M.rd r (i + 1)) ^^^ κ (M.rd r i) = c) : M.RingLink κ c r (i + 1) i := by
  set x := M.rd r (i + 1)
  have hx : M.n.symm x = M.rd r i := by
    show M.n.symm ((⇑M.n)^[i + 1] r) = _
    rw [iterate_succ_apply']; simp [rd]
  have hfe : M.f (M.e x) = M.rd r i := by rw [f_e_eq, hx]
  have hκe : κ (M.e x) = κ (M.rd r i) := by rw [← hfe, (hκ _).1]
  have l1 : M.KLink (M.CDart κ c) x (M.e x) := Or.inr ⟨by show κ x ^^^ κ (M.e x) = c; rw [hκe, h], rfl⟩
  have l2 : M.KLink (M.CDart κ c) (M.e x) (M.rd r i) := Or.inl hfe.symm
  exact EqvGen.trans _ _ _ (EqvGen.rel _ _ l1) (EqvGen.rel _ _ l2)
theorem xor_pair_trans : ∀ a b d c : Fin 4, (a ^^^ b = 0 ∨ a ^^^ b = c) →
    (b ^^^ d = 0 ∨ b ^^^ d = c) → (a ^^^ d = 0 ∨ a ^^^ d = c) := by decide
omit [DecidableEq D] [Finite D] in
theorem kempe_class (M : Map D) {κ : D → Fin 4} (hκ : M.Coloring κ) (c : Fin 4) {x y : D}
    (h : M.Kempe (M.CDart κ c) x y) : κ x ^^^ κ y = 0 ∨ κ x ^^^ κ y = c := by
  refine eqvGen_le (S := fun x y => κ x ^^^ κ y = 0 ∨ κ x ^^^ κ y = c)
    ⟨fun x => Or.inl (by revert x; intro x; generalize κ x = v; revert v; decide),
     fun {x y} h => by rwa [xor_comm4 (κ y)],
     fun {x y z} h1 h2 => xor_pair_trans _ _ _ _ h1 h2⟩ ?_ h
  rintro u v (rfl | ⟨hu, rfl⟩)
  · left; rw [(hκ u).1]; generalize κ u = v; revert v; decide
  · exact Or.inr hu
omit [DecidableEq D] [Finite D] in
theorem ringLink_class (M : Map D) {κ : D → Fin 4} (hκ : M.Coloring κ) (c : Fin 4) (r : D)
    {i j : ℕ} (h : M.RingLink κ c r i j) :
    κ (M.rd r i) ^^^ κ (M.rd r j) = 0 ∨ κ (M.rd r i) ^^^ κ (M.rd r j) = c :=
  kempe_class M hκ c h
theorem ringLink_noncross (M : Map D) (hM : M.Planar) (hp : M.Plain) (κ : D → Fin 4)
    (c : Fin 4) (r : D) {i j l m : ℕ} (hij : i < j) (hjl : j < l) (hlm : l < m)
    (hm : m < minimalPeriod M.n r) (h1 : M.RingLink κ c r i l) (h2 : M.RingLink κ c r j m) :
    M.RingLink κ c r i j := by
  have sc : ∀ s t, M.n.SameCycle (M.rd r s) (M.rd r t) := fun s t =>
    (sameCycle_iter M.n s r).symm.trans (sameCycle_iter M.n t r)
  exact kempe_no_cross M hM hp _ (sc i l) (sc i j) (sc i m)
    (sep_index M.n r hij hjl hlm hm) h1 h2
noncomputable def ringSwitch (M : Map D) (κ : D → Fin 4) (c : Fin 4) (r : D) (S : ℕ → Prop) : D → Fin 4 := by
  classical exact switch κ c fun z => ∃ i, S i ∧ M.Kempe (M.CDart κ c) z (M.rd r i)
omit [DecidableEq D] [Finite D] in
theorem kempe_union (M : Map D) (C : D → Prop) (r : D) (S : ℕ → Prop) {u v : D} (huv : M.Kempe C u v) :
    (∃ i, S i ∧ M.Kempe C u (M.rd r i)) ↔ ∃ i, S i ∧ M.Kempe C v (M.rd r i) := by
  constructor
  · rintro ⟨i, hi, hk⟩; exact ⟨i, hi, (kempe_equiv _ _).trans ((kempe_equiv _ _).symm huv) hk⟩
  · rintro ⟨i, hi, hk⟩; exact ⟨i, hi, (kempe_equiv _ _).trans huv hk⟩
omit [DecidableEq D] [Finite D] in
theorem ringSwitch_coloring (M : Map D) (hp : M.Plain) {κ : D → Fin 4} (hκ : M.Coloring κ) (c : Fin 4) (r : D) (S : ℕ → Prop) :
    M.Coloring (M.ringSwitch κ c r S) := by
  classical exact coloring_switch M hp hκ c _ fun _ _ => kempe_union M _ r S
omit [DecidableEq D] [Finite D] in
theorem ringSwitch_rd (M : Map D) (κ : D → Fin 4) (c : Fin 4) (r : D) {S : ℕ → Prop} [DecidablePred S]
    (hS : ∀ i j, M.RingLink κ c r i j → (S i ↔ S j)) (i : ℕ) :
    M.ringSwitch κ c r S (M.rd r i) = if S i then κ (M.rd r i) ^^^ c else κ (M.rd r i) := by
  classical
  have : (∃ j, S j ∧ M.Kempe (M.CDart κ c) (M.rd r i) (M.rd r j)) ↔ S i :=
    ⟨fun ⟨j, hj, hk⟩ => (hS i j hk).2 hj, fun h => ⟨i, h, (kempe_equiv _ _).refl _⟩⟩
  unfold ringSwitch switch
  by_cases h : S i <;> simp [h, this]
theorem xor_both : ∀ a b c : Fin 4, (a ^^^ c) ^^^ (b ^^^ c) = a ^^^ b := by decide
theorem xor_left : ∀ a b c : Fin 4, a ≠ b → a ^^^ b ≠ c → (a ^^^ c) ^^^ b ≠ c := by decide
theorem xor_twice : ∀ a c : Fin 4, (a ^^^ c) ^^^ c = a := by decide
omit [DecidableEq D] [Finite D] in
theorem ringSwitch_cdart (M : Map D) {κ : D → Fin 4} (hκ : M.Coloring κ) (c : Fin 4) (r : D) (S : ℕ → Prop) :
    M.CDart (M.ringSwitch κ c r S) c = M.CDart κ c := by
  classical
  let P : D → Prop := fun z => ∃ i, S i ∧ M.Kempe (M.CDart κ c) z (M.rd r i)
  funext z
  apply propext
  change ((if P z then κ z ^^^ c else κ z) ^^^ (if P (M.e z) then κ (M.e z) ^^^ c else κ (M.e z)) = c) ↔ κ z ^^^ κ (M.e z) = c
  by_cases h : κ z ^^^ κ (M.e z) = c
  · have e : P z ↔ P (M.e z) := kempe_union M _ r S (EqvGen.rel _ _ (Or.inr ⟨h, rfl⟩))
    refine iff_of_true ?_ h
    simp only [e]
    split_ifs
    · rw [xor_both]; exact h
    · exact h
  · refine iff_of_false ?_ h
    have hne : κ z ≠ κ (M.e z) := fun e => (hκ z).2 e.symm
    split_ifs
    · rw [xor_both]; exact h
    · exact xor_left _ _ _ hne h
    · rw [xor_comm4]; exact xor_left _ _ _ hne.symm (by rwa [xor_comm4])
    · exact h
omit [DecidableEq D] [Finite D] in
theorem ringSwitch_twice (M : Map D) {κ : D → Fin 4} (hκ : M.Coloring κ) (c : Fin 4) (r : D) (S : ℕ → Prop) :
    M.ringSwitch (M.ringSwitch κ c r S) c r S = κ := by
  classical
  have h := M.ringSwitch_cdart hκ c r S
  funext z
  rw [ringSwitch, h]
  unfold ringSwitch switch
  split_ifs
  · exact xor_twice _ _
  · rfl
end Map
end FCT
end

-- FCT.Dred
section
namespace FCT.Dred
def get (v : List ℕ) (i : ℕ) : ℕ := v.getD i 0
theorem get_map_range {k i : ℕ} (g : ℕ → ℕ) (h : i < k) : get ((List.range k).map g) i = g i := by
  simp [get, h]
theorem get_take {l : List ℕ} {n j : ℕ} (h : j < n) : get (l.take n) j = get l j := by
  simp only [get, List.getD_eq_getElem?_getD, List.getElem?_take, h, ite_true]
def flipL (v : List ℕ) (c : ℕ) (S : ℕ → Bool) : List ℕ :=
  (List.range v.length).map (fun i => if S i then get v i ^^^ c else get v i)
theorem flipL_length (v : List ℕ) (c : ℕ) (S : ℕ → Bool) : (flipL v c S).length = v.length := by
  simp [flipL]
theorem get_flipL {v : List ℕ} {c : ℕ} {S : ℕ → Bool} {i : ℕ} (h : i < v.length) :
    get (flipL v c S) i = if S i then get v i ^^^ c else get v i :=
  get_map_range _ h
structure Adm (v : List ℕ) (c : ℕ) (B : ℕ → ℕ → Prop) : Prop where
  equiv : Equivalence B
  edge : ∀ i, i + 1 < v.length → get v (i + 1) ^^^ get v i = c → B (i + 1) i
  wrap : 0 < v.length → get v 0 ^^^ get v (v.length - 1) = c → B 0 (v.length - 1)
  cls : ∀ i j, i < v.length → j < v.length → B i j →
    get v i ^^^ get v j = 0 ∨ get v i ^^^ get v j = c
  noncross : ∀ i j l m, i < j → j < l → l < m → m < v.length → B i l → B j m → B i j
def KClosed (Λ : List ℕ → Prop) : Prop :=
  ∀ v, Λ v → ∀ c, 1 ≤ c → c ≤ 3 → ∃ B, Adm v c B ∧
    ∀ S : ℕ → Bool, (∀ i j, i < v.length → j < v.length → B i j → S i = S j) → Λ (flipL v c S)
def enc : List ℕ → ℕ
  | [] => 0
  | d :: l => d + 4 * enc l
def dec : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, x => x % 4 :: dec k (x / 4)
theorem dec_enc : ∀ v : List ℕ, (∀ d ∈ v, d < 4) → dec v.length (enc v) = v
  | [], _ => rfl
  | d :: l, h => by
    have hd : d < 4 := h d (by simp)
    have hl := dec_enc l (fun x hx => h x (by simp [hx]))
    simp only [List.length_cons, dec, enc]
    rw [show (d + 4 * enc l) % 4 = d by omega, show (d + 4 * enc l) / 4 = enc l by omega, hl]
section Canon
open Classical
variable (B : ℕ → ℕ → Prop) (hB : Equivalence B)
noncomputable def canon (i : ℕ) : ℕ := Nat.find (⟨i, hB.refl i⟩ : ∃ j, B i j)
theorem canon_le (i : ℕ) : canon B hB i ≤ i := Nat.find_min' _ (hB.refl i)
theorem canon_rel (i : ℕ) : B i (canon B hB i) := Nat.find_spec (⟨i, hB.refl i⟩ : ∃ j, B i j)
theorem canon_eq_of {i j : ℕ} (h : B i j) : canon B hB i = canon B hB j := by
  apply le_antisymm
  · exact Nat.find_min' _ (hB.trans h (canon_rel B hB j))
  · exact Nat.find_min' _ (hB.trans (hB.symm h) (canon_rel B hB i))
theorem rel_of_canon_eq {i j : ℕ} (h : canon B hB i = canon B hB j) : B i j := by
  have h1 := canon_rel B hB i
  have h2 := canon_rel B hB j
  rw [h] at h1
  exact hB.trans h1 (hB.symm h2)
theorem canon_canon (i : ℕ) : canon B hB (canon B hB i) = canon B hB i :=
  (canon_eq_of B hB (canon_rel B hB i)).symm
end Canon
def typ (v : List ℕ) (c i : ℕ) : Bool := get v i ^^^ get v 0 == 0 || get v i ^^^ get v 0 == c
theorem xor_pair_iff : ∀ x, x < 4 → ∀ y, y < 4 → ∀ z, z < 4 → ∀ c, c < 4 →
    (x ^^^ y = 0 ∨ x ^^^ y = c) → ((x ^^^ z = 0 ∨ x ^^^ z = c) ↔ (y ^^^ z = 0 ∨ y ^^^ z = c)) := by
  have H : ∀ x y z c : Fin 4, (x.val ^^^ y.val = 0 ∨ x.val ^^^ y.val = c.val) →
      ((x.val ^^^ z.val = 0 ∨ x.val ^^^ z.val = c.val) ↔
        (y.val ^^^ z.val = 0 ∨ y.val ^^^ z.val = c.val)) := by decide
  intro x hx y hy z hz c hc
  exact H ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ ⟨c, hc⟩
theorem typ_eq {v : List ℕ} {c : ℕ} {B : ℕ → ℕ → Prop} (hA : Adm v c B) (hv : ∀ d ∈ v, d < 4)
    (hc : c < 4) {i j : ℕ} (hi : i < v.length) (hj : j < v.length) (h : B i j) :
    typ v c i = typ v c j := by
  have g : ∀ t, get v t < 4 := fun t => by
    unfold get; rw [List.getD_eq_getElem?_getD]
    cases h' : v[t]? with
    | none => simp
    | some d => simp only [Option.getD_some]; exact hv d (List.mem_of_getElem? h')
  have := xor_pair_iff _ (g i) _ (g j) _ (g 0) _ hc (hA.cls i j hi hj h)
  unfold typ
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, beq_iff_eq]
  exact this
def okStep (v : List ℕ) (c : ℕ) (pre : List ℕ) (L : ℕ) : Bool :=
  let i := pre.length
  if typ v c i then
    (L == i || (List.range i).any (fun j => typ v c j && get pre j == L)) &&
    (i == 0 || !(get v i ^^^ get v (i - 1) == c) || L == get pre (i - 1)) &&
    (List.range i).all (fun a => (List.range i).all (fun b => (List.range i).all (fun l =>
      !(a < b && b < l && typ v c a && typ v c b && typ v c l) || !(get pre a == get pre l) ||
        !(L == get pre b) || get pre a == get pre b)))
  else L == i
def wrapOK (v : List ℕ) (c : ℕ) (lab : List ℕ) : Bool :=
  !(get v 0 ^^^ get v (v.length - 1) == c) || get lab 0 == get lab (v.length - 1)
def genAux (v : List ℕ) (c : ℕ) : ℕ → List ℕ → List (List ℕ)
  | 0, pre => if wrapOK v c pre then [pre] else []
  | f + 1, pre => (List.range (pre.length + 1)).flatMap
      (fun L => if okStep v c pre L then genAux v c f (pre ++ [L]) else [])
def gen (v : List ℕ) (c : ℕ) : List (List ℕ) := genAux v c v.length []
noncomputable def labOf (v : List ℕ) (c : ℕ) {B : ℕ → ℕ → Prop} (hA : Adm v c B) : List ℕ :=
  (List.range v.length).map (fun i => if typ v c i then canon B hA.equiv i else i)
theorem mem_gen {v : List ℕ} {c : ℕ} {B : ℕ → ℕ → Prop} (hA : Adm v c B)
    (hv : ∀ d ∈ v, d < 4) (hc : c < 4) : labOf v c hA ∈ gen v c := by
  set k := v.length with hk
  set lab := labOf v c hA with hlab
  have hlen : lab.length = k := by simp [lab, labOf]; rfl
  have hget : ∀ i, i < k → get lab i = if typ v c i then canon B hA.equiv i else i :=
    fun i h => get_map_range _ h
  have ht0 : ∀ i j, i < k → j < k → B i j → typ v c i = typ v c j :=
    fun i j hi hj h => typ_eq hA hv hc hi hj h
  have hcan : ∀ i, i < k → typ v c i = true → canon B hA.equiv i < k ∧
      typ v c (canon B hA.equiv i) = true := by
    intro i hi ht
    have hlt : canon B hA.equiv i < k := lt_of_le_of_lt (canon_le _ _ i) hi
    exact ⟨hlt, (ht0 _ _ hi hlt (canon_rel B hA.equiv i)) ▸ ht⟩
  suffices H : ∀ f n, n + f = k → lab ∈ genAux v c f (lab.take n) by
    have := H k 0 (by omega); simpa [gen] using this
  intro f
  induction f with
  | zero =>
    intro n hn
    have : lab.take n = lab := List.take_of_length_le (by omega)
    rw [this]
    simp only [genAux]
    have hw : wrapOK v c lab = true := by
      unfold wrapOK
      by_cases hk0 : k = 0
      · simp [hk0, ← hk]
      by_cases hc' : get v 0 ^^^ get v (v.length - 1) = c
      · have hB := hA.wrap (by omega) hc'
        have e := ht0 _ _ (by omega) (by omega) hB
        have t0 : typ v c 0 = true := by simp [typ]
        rw [hget 0 (by omega), hget _ (by omega), ← e]
        simp [canon_eq_of B hA.equiv hB, t0]
      · simp [hc']
    simp [hw]
  | succ f ih =>
    intro n hn
    have hn' : n < k := by omega
    have htake : (lab.take n).length = n := by simp [hlen]; omega
    have gp : ∀ j, j < n → get (lab.take n) j = if typ v c j then canon B hA.equiv j else j :=
      fun j hj => by rw [get_take hj, hget j (by omega)]
    set L := if typ v c n then canon B hA.equiv n else n with hL
    simp only [genAux, List.mem_flatMap, List.mem_range]
    refine ⟨L, by
      rw [htake, hL]; split_ifs
      · exact Nat.lt_succ_of_le (canon_le _ _ n)
      · omega, ?_⟩
    have hok : okStep v c (lab.take n) L = true := by
      unfold okStep
      simp only [htake]
      by_cases hty : typ v c n = true
      · rw [if_pos hty]
        have hLn : L = canon B hA.equiv n := by rw [hL, if_pos hty]
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true,
          List.any_eq_true, List.mem_range, Bool.not_eq_true', beq_eq_false_iff_ne]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rcases Nat.eq_or_lt_of_le (canon_le B hA.equiv n) with h | h
          · exact Or.inl (hLn.trans h)
          · right
            obtain ⟨-, htc⟩ := hcan n hn' hty
            refine ⟨canon B hA.equiv n, h, ?_⟩
            rw [htc, gp _ h, if_pos htc, canon_canon, hLn]; simp
        · by_cases h0 : n = 0
          · exact Or.inl (Or.inl h0)
          by_cases hc' : get v n ^^^ get v (n - 1) = c
          · right
            have := hA.edge (n - 1) (by omega) (by rwa [show n - 1 + 1 = n by omega])
            rw [show n - 1 + 1 = n by omega] at this
            have e := ht0 _ _ hn' (by omega) this
            rw [gp _ (by omega), ← e, if_pos hty, hLn]
            exact canon_eq_of B hA.equiv this
          · exact Or.inl (Or.inr hc')
        · intro a ha b hb l hl
          by_cases h1 : (a < b && b < l && typ v c a && typ v c b && typ v c l) = true
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
            obtain ⟨⟨⟨⟨hab, hbl⟩, hta⟩, htb⟩, htl⟩ := h1
            rw [gp a ha, gp l hl, gp b hb, if_pos hta, if_pos htl, if_pos htb]
            by_cases h2 : canon B hA.equiv a = canon B hA.equiv l
            · by_cases h3 : L = canon B hA.equiv b
              · right
                rw [hLn] at h3
                exact canon_eq_of B hA.equiv (hA.noncross a b l n hab hbl hl hn'
                  (rel_of_canon_eq B hA.equiv h2) (rel_of_canon_eq B hA.equiv h3.symm))
              · exact Or.inl (Or.inr h3)
            · exact Or.inl (Or.inl (Or.inr h2))
          · exact Or.inl (Or.inl (Or.inl (by simpa using h1)))
      · rw [if_neg hty]
        simp [hL, hty]
    rw [hok, if_pos rfl]
    have hgn : get lab n = L := by rw [hL]; exact hget n hn'
    have : lab.take n ++ [L] = lab.take (n + 1) := by
      rw [← hgn]
      simp only [get, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some, List.take_add_one,
        List.getElem?_eq_getElem (by omega)]
      rfl
    rw [this]
    exact ih (n + 1) (by omega)
def cutBy (v : List ℕ) (c : ℕ) (lab : List ℕ) (y₁ y₂ : ℕ) : Bool :=
  (List.range v.length).any (fun a => (List.range v.length).any (fun b =>
    typ v c a && typ v c b && get lab a == get lab b && y₁ < a && a < y₂ && (b < y₁ || y₂ < b)))
def notSep (v : List ℕ) (c : ℕ) (lab : List ℕ) (y y' : ℕ) : Bool :=
  if y ≤ y' then !cutBy v c lab y y' else !cutBy v c lab y' y
def minL (init : ℕ) : List ℕ → ℕ
  | [] => init
  | a :: l => min a (minL init l)
theorem minL_le_mem (init : ℕ) : ∀ l, ∀ x ∈ l, minL init l ≤ x
  | [], x, h => absurd h (by simp)
  | a :: l, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (minL_le_mem init l x h)
def kstep (v : List ℕ) (c : ℕ) (lab cur : List ℕ) : List ℕ :=
  (List.range v.length).map (fun y => if typ v c y then get lab y else
    minL (get cur y) (((List.range v.length).filter
      (fun y' => !typ v c y' && notSep v c lab y y')).map (get cur)))
def klab (v : List ℕ) (c : ℕ) (lab : List ℕ) : List ℕ :=
  kstep v c lab ((List.range v.length).map (fun y => if typ v c y then get lab y else y + v.length))
def kfix (v : List ℕ) (c : ℕ) (lab : List ℕ) : Bool := kstep v c lab (klab v c lab) == klab v c lab
theorem klab_eq_of_fix {v : List ℕ} {c : ℕ} {lab : List ℕ} (hf : kfix v c lab = true)
    {y y' : ℕ} (hy : y < v.length) (hy' : y' < v.length) (ty : typ v c y = false)
    (ty' : typ v c y' = false) (hs : notSep v c lab y y' = true) :
    get (klab v c lab) y = get (klab v c lab) y' := by
  simp only [kfix, beq_iff_eq] at hf
  set K := klab v c lab
  have hsym : notSep v c lab y' y = true := by
    unfold notSep at hs ⊢
    rcases lt_trichotomy y y' with h | rfl | h
    · rw [if_neg (by omega)]; rwa [if_pos h.le] at hs
    · exact hs
    · rw [if_pos h.le]; rwa [if_neg (by omega)] at hs
  have le1 : ∀ u w, u < v.length → w < v.length → typ v c u = false → typ v c w = false →
      notSep v c lab u w = true → get K u ≤ get K w := by
    intro u w hu hw tu tw h
    have : get (kstep v c lab K) u = get K u := congrArg (fun l => get l u) hf
    rw [← this]
    unfold kstep
    rw [get_map_range _ hu, if_neg (by simp [tu])]
    apply minL_le_mem
    simp only [List.mem_map, List.mem_filter, List.mem_range]
    exact ⟨w, ⟨hw, by simp [tw, h]⟩, rfl⟩
  exact le_antisymm (le1 _ _ hy hy' ty ty' hs) (le1 _ _ hy' hy ty' ty hsym)
theorem klab_typ {v : List ℕ} {c : ℕ} {lab : List ℕ} {y : ℕ} (hy : y < v.length)
    (ty : typ v c y = true) : get (klab v c lab) y = get lab y := by
  unfold klab kstep; rw [get_map_range _ hy, if_pos ty]
theorem notSep_of_rel {v : List ℕ} {c : ℕ} {B : ℕ → ℕ → Prop} (hA : Adm v c B)
    (hv : ∀ d ∈ v, d < 4) (hc : c < 4) {y y' : ℕ} (hy : y < v.length) (hy' : y' < v.length)
    (ty : typ v c y = false) (h : B y y') : notSep v c (labOf v c hA) y y' = true := by
  have key : ∀ u w, u < v.length → w < v.length → u ≤ w → typ v c u = false → B u w →
      cutBy v c (labOf v c hA) u w = false := by
    intro u w hu hw huw tu hB
    unfold cutBy
    rw [List.any_eq_false]; intro a ha; rw [List.mem_range] at ha
    intro hany
    obtain ⟨b, hb, hcond⟩ := List.any_eq_true.1 hany
    rw [List.mem_range] at hb
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true] at hcond
    obtain ⟨⟨⟨⟨⟨ta, tb⟩, hab⟩, hua⟩, haw⟩, hbo⟩ := hcond
    simp only [labOf, get_map_range _ ha, get_map_range _ hb, if_pos ta, if_pos tb] at hab
    have hBab := rel_of_canon_eq B hA.equiv hab
    have hcross : B u a := by
      rcases hbo with hbu | hwb
      ·
        have := hA.noncross b u a w hbu hua haw hw (hA.equiv.symm hBab) hB
        have := typ_eq hA hv hc hb hu this
        rw [tb, tu] at this; exact absurd this (by simp)
      · exact hA.noncross u a w b hua haw hwb hb hB hBab
    have := typ_eq hA hv hc hu ha hcross
    rw [tu, ta] at this; exact absurd this (by simp)
  unfold notSep
  have ty' : typ v c y' = false := (typ_eq hA hv hc hy hy' h) ▸ ty
  split_ifs with hle
  · simp [key y y' hy hy' hle ty h]
  · simp [key y' y hy' hy (by omega) ty' (hA.equiv.symm h)]
def removable (bad : ℕ) (v : List ℕ) : Bool :=
  (List.range 3).any fun c' =>
    (gen v (c' + 1)).all fun lab =>
      let K := klab v (c' + 1) lab
      let Ls := K.dedup
      kfix v (c' + 1) lab &&
      (List.range (2 ^ Ls.length)).any fun r =>
        !bad.testBit (enc (flipL v (c' + 1) (fun i => r.testBit (Ls.idxOf (get K i)))))
section Sound
variable (k : ℕ) (Λ : List ℕ → Prop)
def Inv (bad : ℕ) : Prop := ∀ v, Λ v → bad.testBit (enc v) = true
variable {k Λ}
theorem removable_sound (hK : KClosed Λ) (hlen : ∀ v, Λ v → v.length = k ∧ ∀ d ∈ v, d < 4)
    {bad : ℕ} (hI : Inv Λ bad) {v : List ℕ} (hv : Λ v) (hr : removable bad v = true) : False := by
  simp only [removable, List.any_eq_true, List.all_eq_true, List.mem_range,
    Bool.not_eq_true', Bool.and_eq_true] at hr
  obtain ⟨c', hc', hall⟩ := hr
  obtain ⟨B, hA, hS⟩ := hK v hv (c' + 1) (by omega) (by omega)
  have h4 := (hlen v hv).2
  obtain ⟨hfix, r, -, hr⟩ := hall _ (mem_gen hA h4 (by omega))
  set lab := labOf v (c' + 1) hA
  set K := klab v (c' + 1) lab
  have hsat : ∀ i j, i < v.length → j < v.length → B i j →
      (fun i => r.testBit (K.dedup.idxOf (get K i))) i =
        (fun i => r.testBit (K.dedup.idxOf (get K i))) j := by
    intro i j hi hj hB
    have e : get K i = get K j := by
      have ht := typ_eq hA h4 (by omega) hi hj hB
      cases hti : typ v (c' + 1) i
      · exact klab_eq_of_fix hfix hi hj hti (ht ▸ hti)
          (notSep_of_rel hA h4 (by omega) hi hj hti hB)
      · rw [klab_typ hi hti, klab_typ hj (ht ▸ hti)]
        simp only [lab, labOf, get_map_range _ hi, get_map_range _ hj, if_pos hti,
          if_pos (ht ▸ hti)]
        exact canon_eq_of B hA.equiv hB
    simp only [e]
  have := hI _ (hS _ hsat)
  rw [this] at hr; exact absurd hr (by simp)
theorem testBit_xor_pow (bad x y : ℕ) :
    (bad ^^^ 2 ^ x).testBit y = (bad.testBit y ^^ decide (y = x)) := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases h : y = x
  · simp [h]
  · simp [h, Ne.symm h]
end Sound
end FCT.Dred
namespace FCT.Dred
def stepsOK (k : ℕ) : ℕ → List ℕ → ℕ → Bool
  | b, [], b' => b == b'
  | b, x :: xs, b' => (b.testBit x && removable b (dec k x)) && stepsOK k (b ^^^ 2 ^ x) xs b'
theorem stepsOK_inv {k : ℕ} {Λ : List ℕ → Prop} (hK : KClosed Λ)
    (hlen : ∀ v, Λ v → v.length = k ∧ ∀ d ∈ v, d < 4) :
    ∀ xs b b', stepsOK k b xs b' = true → Inv Λ b → Inv Λ b' := by
  intro xs
  induction xs with
  | nil => intro b b' h hI; simp only [stepsOK, beq_iff_eq] at h; subst h; exact hI
  | cons x xs ih =>
    intro b b' h hI
    simp only [stepsOK, Bool.and_eq_true] at h
    obtain ⟨⟨hb, hr⟩, hrest⟩ := h
    apply ih _ _ hrest
    intro v hv
    rw [testBit_xor_pow, hI v hv]
    have : enc v ≠ x := by
      intro e
      have hd := dec_enc v (hlen v hv).2
      rw [(hlen v hv).1, e] at hd
      rw [hd] at hr
      exact removable_sound hK hlen hI hv hr
    simp [this]
theorem inv_zero {Λ : List ℕ → Prop} (h : Inv Λ 0) : ∀ v, ¬ Λ v := by
  intro v hv; have := h v hv; simp at this
end FCT.Dred
end

-- FCT.Conf
section
namespace FCT.Dred
structure Conf where
  m : ℕ
  nL : List ℕ
  niL : List ℕ
  eL : List ℕ
  faceL : List ℕ
  ringL : List ℕ
  nF : ℕ
namespace Conf
variable (C : Conf)
def k : ℕ := C.ringL.length
def nC (y : ℕ) : ℕ := get C.nL y
def ni (y : ℕ) : ℕ := get C.niL y
def eC (y : ℕ) : ℕ := get C.eL y
def face (y : ℕ) : ℕ := get C.faceL y
def ring (i : ℕ) : ℕ := get C.ringL i
def inner (y : ℕ) : Bool := C.eC y != y
def fC (y : ℕ) : ℕ := C.ni (C.eC y)
def walk : ℕ → ℕ → ℕ
  | 0, z => z
  | f + 1, z => if C.inner z then walk f (C.fC z) else z
def pairs : List (ℕ × ℕ) :=
  ((List.range C.m).filter C.inner).map
    (fun y => (min (C.face y) (C.face (C.eC y)), max (C.face y) (C.face (C.eC y))))
def okNew (col : List ℕ) (j a : ℕ) : Bool :=
  C.pairs.all (fun pq => !(pq.2 == j) || (decide (pq.1 < j) && get col pq.1 != a))
def search : ℕ → List ℕ → Bool
  | 0, _ => true
  | f + 1, col => (List.range 4).any (fun a => C.okNew col col.length a && search f (col ++ [a]))
def initOK (v : List ℕ) : Bool :=
  C.pairs.all (fun pq => !(decide (pq.2 < v.length)) ||
    (decide (pq.1 < pq.2) && get v pq.1 != get v pq.2))
def goodV (v : List ℕ) : Bool := C.initOK v && C.search (C.nF - v.length) v
def valid : Bool :=
  (List.range C.m).all (fun y => decide (C.nC y < C.m) && decide (C.ni y < C.m) &&
    C.nC (C.ni y) == y && C.ni (C.nC y) == y && decide (C.eC y < C.m) && C.eC (C.eC y) == y &&
    (!C.inner y || C.face (C.fC y) == C.face y) && decide (C.face y < C.nF) &&
    (C.inner y || (List.range C.k).any (fun i => C.ring i == y))) &&
  decide (C.k ≤ C.nF) && decide (0 < C.k) &&
  (List.range C.k).all (fun i => decide (C.ring i < C.m) && !C.inner (C.ring i) &&
    C.face (C.ring i) == i && C.walk C.m (C.ni (C.ring ((i + 1) % C.k))) == C.ring i) &&
  (List.range C.k).all (fun i => (List.range C.k).all (fun j => C.ring i != C.ring j || i == j)) &&
  (List.range C.m).any (fun y => C.inner y)
def PairsOK (col : List ℕ) : Prop :=
  ∀ pq ∈ C.pairs, pq.2 < col.length → pq.1 < pq.2 ∧ get col pq.1 ≠ get col pq.2
theorem get_append_lt {l : List ℕ} {j : ℕ} (t : List ℕ) (h : j < l.length) :
    get (l ++ t) j = get l j := by
  simp only [get, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem get_append_len (l : List ℕ) (a : ℕ) : get (l ++ [a]) l.length = a := by
  simp [get]
theorem search_sound : ∀ f col, C.search f col = true → C.PairsOK col → (∀ d ∈ col, d < 4) →
    ∃ ext : List ℕ, ext.length = f ∧ (∀ d ∈ col ++ ext, d < 4) ∧ C.PairsOK (col ++ ext) := by
  intro f
  induction f with
  | zero => intro col _ h1 h2; exact ⟨[], rfl, by simpa using h2, by simpa using h1⟩
  | succ f ih =>
    intro col hs hP h4
    simp only [search, List.any_eq_true, List.mem_range, Bool.and_eq_true] at hs
    obtain ⟨a, ha, hok, hs⟩ := hs
    have hP' : C.PairsOK (col ++ [a]) := by
      intro pq hpq hlt
      simp only [List.length_append, List.length_singleton] at hlt
      rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h | h
      · obtain ⟨h1, h2⟩ := hP pq hpq h
        refine ⟨h1, ?_⟩
        rw [get_append_lt _ (by omega), get_append_lt _ h]; exact h2
      · simp only [okNew, List.all_eq_true] at hok
        have := hok pq hpq
        simp only [h, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
          decide_eq_true_eq, bne_iff_ne, ne_eq] at this
        refine ⟨by omega, ?_⟩
        rw [get_append_lt _ this.1, h, get_append_len]; exact this.2
    obtain ⟨ext, hl, h4', hP''⟩ := ih (col ++ [a]) hs hP' (by
      intro d hd; simp only [List.mem_append, List.mem_singleton] at hd
      rcases hd with hd | rfl
      · exact h4 d hd
      · exact ha)
    exact ⟨a :: ext, by simp [hl], by simpa using h4', by simpa using hP''⟩
theorem initOK_sound {v : List ℕ} (h : C.initOK v = true) : C.PairsOK v := by
  intro pq hpq hlt
  simp only [initOK, List.all_eq_true] at h
  have := h pq hpq
  simp only [hlt, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq, bne_iff_ne, ne_eq] at this
  exact this
theorem goodV_sound {v : List ℕ} (h : C.goodV v = true) (h4 : ∀ d ∈ v, d < 4)
    (hk : v.length ≤ C.nF) :
    ∃ col : List ℕ, col.length = C.nF ∧ (∀ d ∈ col, d < 4) ∧
      (∀ i, i < v.length → get col i = get v i) ∧ C.PairsOK col := by
  simp only [goodV, Bool.and_eq_true] at h
  obtain ⟨ext, hl, h4', hP⟩ := C.search_sound _ v h.2 (C.initOK_sound h.1) h4
  refine ⟨v ++ ext, by simp [hl]; omega, h4', fun i hi => get_append_lt _ hi, hP⟩
theorem walk_spec : ∀ f z, C.inner (C.walk f z) = false →
    ∃ j, (C.fC)^[j] z = C.walk f z ∧ ∀ i < j, C.inner ((C.fC)^[i] z) = true := by
  intro f
  induction f with
  | zero => intro z _; exact ⟨0, rfl, fun i hi => absurd hi (by omega)⟩
  | succ f ih =>
    intro z h
    by_cases hz : C.inner z = true
    · simp only [walk, hz, ite_true] at h ⊢
      obtain ⟨j, hj, hI⟩ := ih _ h
      refine ⟨j + 1, by rw [Function.iterate_succ_apply]; exact hj, fun i hi => ?_⟩
      rcases i with _ | i
      · simpa using hz
      · rw [Function.iterate_succ_apply]; exact hI i (by omega)
    · simp only [walk, hz] at h ⊢
      exact ⟨0, rfl, fun i hi => absurd hi (by omega)⟩
end Conf
def properV (k : ℕ) (v : List ℕ) : Bool :=
  (List.range k).all (fun i => get v i != get v ((i + k - 1) % k))
def initChunk (C : Conf) (b0 lo n : ℕ) : Bool :=
  (List.range n).all (fun t => !properV C.k (dec C.k (lo + t)) || b0.testBit (lo + t) ||
    C.goodV (dec C.k (lo + t)))
theorem initChunk_add (C : Conf) (b0 lo n1 n2 : ℕ) :
    initChunk C b0 lo (n1 + n2) = (initChunk C b0 lo n1 && initChunk C b0 (lo + n1) n2) := by
  simp only [initChunk, List.range_add, List.all_append, List.all_map, Function.comp_def,
    Nat.add_assoc]
end FCT.Dred
namespace FCT.Dred
theorem initChunks (C : Conf) (b0 n : ℕ) :
    ∀ J, (∀ j < J, initChunk C b0 (j * n) n = true) → initChunk C b0 0 (J * n) = true := by
  intro J
  induction J with
  | zero => intro _; simp [initChunk]
  | succ J ih =>
    intro h
    rw [Nat.succ_mul, initChunk_add, ih (fun j hj => h j (by omega)), Bool.true_and,
      Nat.zero_add]
    exact h J (by omega)
def DRed (C : Conf) : Prop :=
  ∃ b0, initChunk C b0 0 (4 ^ C.k) = true ∧
    ∀ Λ : List ℕ → Prop, KClosed Λ → (∀ v, Λ v → v.length = C.k ∧ ∀ d ∈ v, d < 4) →
      Inv Λ b0 → ∀ v, ¬ Λ v
end FCT.Dred
end

-- FCT.Bulk.Core
section
namespace FCT.Bulk
def dswap (S d M : Nat) : Nat :=
  let t := Nat.land (Nat.xor (Nat.shiftRight S d) S) M
  Nat.xor (Nat.xor S t) (Nat.shiftLeft t d)
def net : List (Nat × Nat) → Nat → Nat
  | [], S => S
  | p :: t, S => net t (dswap S p.1 p.2)
def diff (S T : Nat) : Nat := Nat.xor S (Nat.land S T)
def repF (x p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, r =>
    if r = 0 then 0 else
    let h := repF x p f (r / 2)
    let hh := Nat.lor h (Nat.shiftLeft h (p * (r / 2)))
    if r % 2 = 1 then Nat.lor (Nat.shiftLeft hh p) x else hh
def rep (x p r : Nat) : Nat := repF x p 64 r
def ones (w : Nat) : Nat := Nat.shiftLeft 1 w - 1
def plane (n q c : Nat) : Nat :=
  rep (Nat.shiftLeft (ones (3 ^ q)) (c * 3 ^ q)) (3 ^ (q + 1)) (3 ^ (n - (q + 1)))
def trq (n a b q S : Nat) : Nat := dswap S ((b - a) * 3 ^ q) (plane n q a)
def trAll (n a b : Nat) : Nat → Nat → Nat
  | 0, S => S
  | q + 1, S => trAll n a b q (trq n a b q S)
def clos (n S : Nat) : Nat :=
  let Y := Nat.lor S (trAll n 1 2 n S)
  Nat.lor (Nat.lor Y (trAll n 0 1 n Y)) (trAll n 0 2 n Y)
def ch : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => ch n k + ch n (k + 1)
def off (n : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => off n j + ch n j * 2 ^ j
def bsize (n j : Nat) : Nat := ch n j * 2 ^ j
def getBlk (n j X : Nat) : Nat := Nat.land (Nat.shiftRight X (off n j)) (ones (bsize n j))
def ymask (n j s : Nat) : Nat :=
  rep (ones (ch n j * 2 ^ (s - 1))) (ch n j * 2 ^ s) (2 ^ (j - s))
def tog (n j s S : Nat) : Nat :=
  match Nat.ble s j with
  | true => dswap S (ch n j * 2 ^ (s - 1)) (ymask n j s)
  | false => S
def gapp (n j : Nat) : List Nat → Nat → Nat
  | [], S => S
  | s :: T, S => gapp n j T (tog n j s S)
def sat (n j : Nat) : List (List Nat) → Nat → Nat
  | [], S => S
  | T :: G, S => match Nat.beq S 0 with
    | true => 0
    | false => sat n j G (Nat.land S (gapp n j T S))
def stay (n j : Nat) (X : Nat) : List (List (List Nat)) → Nat
  | [] => 0
  | G :: t => Nat.lor (sat n j G X) (stay n j X t)
def mOf (j : Nat) : Nat := (j + 1) / 2
def remBlk (gt : Nat → List (List (List Nat))) (n j X : Nat) : Nat :=
  let Xb := getBlk n j X
  match Nat.beq Xb 0 with
  | true => 0
  | false => Nat.shiftLeft (diff Xb (stay n j Xb (gt (mOf j)))) (off n j)
def remAll (gt : Nat → List (List (List Nat))) (n X : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => Nat.lor (remAll gt n X j) (remBlk gt n (j + 1) X)
def round (gt : Nat → List (List (List Nat))) (n : Nat) (B : List (Nat × Nat)) (L : Nat) : Nat :=
  let R := net B.reverse (remAll gt n (net B L) n)
  diff L (clos n R)
namespace Glue
def pairs : List (Nat × Nat) := [(1, 2), (1, 3), (2, 1), (2, 3), (3, 1), (3, 2)]
def gmv (W p a q b a' b' S : Nat) : Nat :=
  Nat.shiftLeft
    (Nat.shiftRight (Nat.land (Nat.land S (plane W p a)) (plane W q b)) (a * 3 ^ p + b * 3 ^ q))
    (a' * 3 ^ p + b' * 3 ^ q)
def gmv1 (W p a a' S : Nat) : Nat :=
  Nat.shiftLeft (Nat.shiftRight (Nat.land S (plane W p a)) (a * 3 ^ p)) (a' * 3 ^ p)
def stepY (W p p2 S : Nat) : Nat :=
  pairs.foldl (fun acc ab =>
    Nat.lor acc (gmv W p (ab.1 - 1) p2 0 (ab.2 - 1) ((ab.1 ^^^ ab.2) - 1) S)) 0
def stepH (W p p2 S : Nat) : Nat :=
  pairs.foldl (fun acc ab =>
    Nat.lor acc (gmv W p (ab.1 - 1) p2 (ab.2 - 1) ((ab.1 ^^^ ab.2) - 1) 0 S)) 0
def corners : List (Nat × Nat × Nat × Nat) := [
  (2, 2, 3, 3), (2, 3, 3, 2), (3, 2, 2, 3), (3, 3, 2, 2), (1, 1, 3, 3), (1, 3, 3, 1),
  (3, 1, 1, 3), (3, 3, 1, 1), (1, 1, 2, 2), (1, 2, 2, 1), (2, 1, 1, 2), (2, 2, 1, 1)]
def stepX (W p p2 S : Nat) : Nat :=
  corners.foldl (fun acc c => Nat.lor acc (gmv W p (c.1 - 1) p2 (c.2.1 - 1) (c.2.2.1 - 1) (c.2.2.2 - 1) S)) 0
def deadFrom (W : Nat) : Nat → Nat → Nat
  | 0, _ => ones (3 ^ W)
  | f + 1, q => match Nat.ble W q with
    | true => ones (3 ^ W)
    | false => Nat.land (plane W q 0) (deadFrom W f (q + 1))
def init (W : Nat) : Nat :=
  let D := deadFrom W W 3
  pairs.foldl (fun acc ab => Nat.lor acc
    (Nat.land (Nat.land (Nat.land D (plane W 0 (ab.1 - 1))) (plane W 1 (ab.2 - 1)))
      (plane W 2 ((ab.1 ^^^ ab.2) - 1)))) 0
def run (W : Nat) : List (Nat × Nat × Nat) → Nat → Nat
  | [], S => S
  | (t, p, p2) :: L, S => run W L (match t with | 0 => stepY W p p2 S | 1 => stepH W p p2 S | _ => stepX W p p2 S)
def codes9 : List (Nat × Nat) := [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)]
def swapS (W p q S : Nat) : Nat :=
  codes9.foldl (fun acc ab => Nat.lor acc (gmv W p ab.1 q ab.2 ab.2 ab.1 S)) 0
def swaps (W : Nat) : List (Nat × Nat) → Nat → Nat
  | [], S => S
  | (p, q) :: L, S => swaps W L (swapS W p q S)
def proj (W q S : Nat) : Nat :=
  Nat.lor (gmv1 W q 0 0 S) (Nat.lor (gmv1 W q 1 0 S) (gmv1 W q 2 0 S))
def good (W k : Nat) (st : List (Nat × Nat × Nat)) (sw : List (Nat × Nat)) : Nat :=
  proj W (k - 1) (swaps W sw (run W st (init W)))
def xorPl (n : Nat) : Nat → Nat × Nat × Nat × Nat
  | 0 => (ones (3 ^ n), 0, 0, 0)
  | r + 1 =>
    match xorPl n r with
    | (a0, a1, a2, a3) =>
      let p0 := plane n r 0
      let p1 := plane n r 1
      let p2 := plane n r 2
      (Nat.lor (Nat.land a1 p0) (Nat.lor (Nat.land a2 p1) (Nat.land a3 p2)),
       Nat.lor (Nat.land a0 p0) (Nat.lor (Nat.land a3 p1) (Nat.land a2 p2)),
       Nat.lor (Nat.land a3 p0) (Nat.lor (Nat.land a0 p1) (Nat.land a1 p2)),
       Nat.lor (Nat.land a2 p0) (Nat.lor (Nat.land a1 p1) (Nat.land a0 p2)))
def valid (n : Nat) : Nat := diff (ones (3 ^ n)) (xorPl n n).1
end Glue
def region (n j : Nat) : Nat := Nat.shiftLeft (ones (bsize n j)) (off n j)
def togF (n j s X : Nat) : Nat :=
  Nat.lor (diff X (region n j)) (Nat.shiftLeft (tog n j s (getBlk n j X)) (off n j))
def cntPl (pl : Nat → Nat → Nat) (all : Nat) : Nat → List Nat
  | 0 => [all]
  | r + 1 =>
    let prev := cntPl pl all r
    let z := pl r 0
    let nz := Nat.lor (pl r 1) (pl r 2)
    (List.range (r + 2)).map (fun t => Nat.lor (Nat.land (prev.getD t 0) z)
      (if t = 0 then 0 else Nat.land (prev.getD (t - 1) 0) nz))
def swapc (c : Nat) : Nat := match c with | 1 => 2 | 2 => 1 | _ => c
def eform (pl : Nat → Nat → Nat) (all n j s q c : Nat) : Nat :=
  let Z := Nat.land (Nat.lor (pl q 1) (pl q 2)) ((cntPl pl all q).getD (s - 1) 0)
  let M := Nat.land ((cntPl pl all n).getD j 0) Z
  Nat.lor (diff (pl q c) M) (Nat.land (pl q (swapc c)) M)
def togOK (pl : Nat → Nat → Nat) (all n j s : Nat) : Bool :=
  Nat.ble 1 s && Nat.ble s j &&
  Nat.beq (Nat.land (ymask n j s) (Nat.shiftLeft (ymask n j s) (ch n j * 2 ^ (s - 1)))) 0 &&
  Nat.blt (Nat.shiftLeft (ymask n j s) (ch n j * 2 ^ (s - 1))) (2 ^ bsize n j) &&
  Nat.beq (togF n j s all) all &&
  (List.range n).all (fun q => (List.range 3).all (fun c =>
    Nat.beq (togF n j s (pl q c)) (eform pl all n j s q c)))
def regOK (pl : Nat → Nat → Nat) (all n j : Nat) : Bool :=
  Nat.beq (Nat.land all (region n j)) ((cntPl pl all n).getD j 0)
def swp (a b c : Nat) : Nat := if c = a then b else if c = b then a else c
def trOK (n a b : Nat) : Bool :=
  (List.range n).all (fun q => Nat.beq (Nat.land (plane n q a)
    (Nat.shiftLeft (plane n q a) ((b - a) * 3 ^ q))) 0) &&
  Nat.beq (trAll n a b n (ones (3 ^ n))) (ones (3 ^ n)) &&
  (List.range n).all (fun q => (List.range 3).all (fun c =>
    Nat.beq (trAll n a b n (plane n q c)) (plane n q (swp a b c))))
def closOK (n : Nat) : Bool := trOK n 1 2 && trOK n 0 1 && trOK n 0 2
theorem closOK_of {n : Nat} (h : trOK n 1 2 = true) (h' : trOK n 0 1 = true) (h'' : trOK n 0 2 = true) : closOK n = true := by
  rw [closOK, h, h', h'']; rfl
def svalB (l : List Nat) (g L : Nat) : Nat :=
  if l.getD L 0 == L &&
      (List.range l.length).any (fun J => decide (J ≤ g) && l.getD J 0 == L) &&
      (List.range l.length).any (fun J => decide (g < J) && l.getD J 0 == L)
    then ((List.range l.length).filter (fun J => decide (J ≤ g) && l.getD J 0 == L)).length else 0
def sigC (l : List Nat) (g : Nat) : Nat :=
  (List.range l.length).foldr (fun L acc => svalB l g L + (l.length + 1) * acc) 0
def clsKey (l : List Nat) (r : Nat) : Nat :=
  if r % 2 = 0 then l.getD (r / 2) 0 else l.length + 1 + sigC l (r / 2)
def dedupL : List Nat → List Nat → List Nat
  | [], acc => acc
  | x :: t, acc => dedupL t (if acc.contains x then acc else acc ++ [x])
def runKeys (m : Nat) (l : List Nat) : List Nat := (List.range (2 * m)).map (clsKey l)
def tglK (m : Nat) (ks : List Nat) (K : Nat) : List Nat :=
  (List.range (2 * m)).filterMap (fun r =>
    if (ks.getD r 0 == K) != (ks.getD ((r + 1) % (2 * m)) 0 == K) then some (r + 1) else none)
def gensOf (m : Nat) (l : List Nat) : List (List Nat) :=
  let ks := runKeys m l
  ((dedupL ks []).map (tglK m ks)).dropLast
def okExt (l : List Nat) (x : Nat) : Bool :=
  (x == l.length || (decide (x < l.length) && l.getD x 0 == x)) &&
  (List.range l.length).all (fun j1 => (List.range l.length).all (fun j2 =>
    (List.range l.length).all (fun j3 =>
      !(decide (j1 < j2) && decide (j2 < j3) && l.getD j1 0 == l.getD j3 0 &&
        l.getD j2 0 == x && l.getD j1 0 != l.getD j2 0))))
def ncAux : Nat → List (List Nat)
  | 0 => [[]]
  | t + 1 => (ncAux t).flatMap (fun l =>
      (List.range (t + 1)).filterMap (fun x => if okExt l x then some (l ++ [x]) else none))
end FCT.Bulk
end

-- FCT.Bulk.Bits
section
namespace FCT.Bulk
open Nat
def WF (d M : ℕ) : Prop := Nat.land M (M <<< d) = 0
theorem wf_spec {d M : ℕ} (h : WF d M) (i : ℕ) (hi : M.testBit i) : M.testBit (i + d) = false := by
  have h1 : (Nat.land M (M <<< d)).testBit (i + d) = false := by rw [h]; simp
  change (M &&& (M <<< d)).testBit (i + d) = false at h1
  rw [Nat.testBit_and, Nat.testBit_shiftLeft] at h1
  simpa [hi] using h1
def dsIdx (d M i : ℕ) : ℕ :=
  if M.testBit i then i + d else if d ≤ i ∧ M.testBit (i - d) then i - d else i
theorem testBit_dswap {d M : ℕ} (h : WF d M) (S i : ℕ) :
    (dswap S d M).testBit i = S.testBit (dsIdx d M i) := by
  unfold dswap dsIdx
  change ((S ^^^ ((S >>> d ^^^ S) &&& M)) ^^^ (((S >>> d ^^^ S) &&& M) <<< d)).testBit i = _
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases hM : M.testBit i
  · have h2 : ¬ (d ≤ i ∧ M.testBit (i - d) = true) := by
      rintro ⟨hd, hm⟩
      have := wf_spec h (i - d) hm
      rw [Nat.sub_add_cancel hd, hM] at this
      exact absurd this (by simp)
    have h3 : (decide (i ≥ d) && ((S.testBit (d + (i - d)) ^^ S.testBit (i - d)) &&
        M.testBit (i - d))) = false := by
      by_cases hd : d ≤ i
      · have : M.testBit (i - d) = false := by
          by_contra hc; exact h2 ⟨hd, by simpa using hc⟩
        simp [this]
      · simp [hd]
    rw [h3, if_pos hM, hM, Nat.add_comm d i]
    cases S.testBit i <;> cases S.testBit (i + d) <;> rfl
  · rw [if_neg hM]
    simp only [Bool.not_eq_true] at hM
    simp only [hM, Bool.and_false, Bool.xor_false]
    by_cases h2 : d ≤ i ∧ M.testBit (i - d) = true
    · rw [if_pos h2]
      obtain ⟨hd, hm⟩ := h2
      rw [hm, Nat.add_sub_cancel' hd]
      simp only [ge_iff_le, hd, decide_true, Bool.and_true, Bool.true_and]
      cases S.testBit i <;> cases S.testBit (i - d) <;> rfl
    · rw [if_neg h2]
      have : (decide (i ≥ d) && ((S.testBit (d + (i - d)) ^^ S.testBit (i - d)) &&
          M.testBit (i - d))) = false := by
        by_cases hd : d ≤ i
        · have : M.testBit (i - d) = false := by
            by_contra hc; exact h2 ⟨hd, by simpa using hc⟩
          simp [this]
        · simp [hd]
      rw [this, Bool.xor_false]
theorem dsIdx_dsIdx {d M : ℕ} (h : WF d M) (i : ℕ) : dsIdx d M (dsIdx d M i) = i := by
  unfold dsIdx
  by_cases hM : M.testBit i
  · have h1 := wf_spec h i hM
    simp [hM, h1]
  · by_cases h2 : d ≤ i ∧ M.testBit (i - d) = true
    · obtain ⟨hd, hm⟩ := h2
      simp [hM, hd, hm, Nat.sub_add_cancel hd]
    · simp only [hM, Bool.false_eq_true, ite_false, h2]
theorem dswap_dswap {d M : ℕ} (h : WF d M) (S : ℕ) : dswap (dswap S d M) d M = S := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_dswap h, testBit_dswap h, dsIdx_dsIdx h]
def NetWF : List (ℕ × ℕ) → Prop
  | [] => True
  | p :: t => WF p.1 p.2 ∧ NetWF t
def netIdx : List (ℕ × ℕ) → ℕ → ℕ
  | [], i => i
  | p :: t, i => dsIdx p.1 p.2 (netIdx t i)
theorem testBit_net : ∀ (B : List (ℕ × ℕ)), NetWF B → ∀ S i,
    (net B S).testBit i = S.testBit (netIdx B i)
  | [], _, S, i => rfl
  | p :: t, h, S, i => by
    simp only [net, netIdx]
    rw [testBit_net t h.2, testBit_dswap h.1]
theorem net_append : ∀ (B C : List (ℕ × ℕ)) (S : ℕ), net (B ++ C) S = net C (net B S)
  | [], _C, _S => rfl
  | _p :: t, C, _S => net_append t C _
theorem netWF_append : ∀ (B C : List (ℕ × ℕ)), NetWF B → NetWF C → NetWF (B ++ C)
  | [], _, _, hC => hC
  | _ :: t, C, hB, hC => ⟨hB.1, netWF_append t C hB.2 hC⟩
theorem netWF_reverse : ∀ (B : List (ℕ × ℕ)), NetWF B → NetWF B.reverse
  | [], _ => trivial
  | p :: t, h => by
    rw [List.reverse_cons]; exact netWF_append _ _ (netWF_reverse t h.2) ⟨h.1, trivial⟩
theorem net_reverse_net : ∀ (B : List (ℕ × ℕ)), NetWF B → ∀ S, net B.reverse (net B S) = S
  | [], _, S => rfl
  | p :: t, h, S => by
    rw [List.reverse_cons, net_append]
    simp only [net]
    rw [net_reverse_net t h.2, dswap_dswap h.1]
theorem net_net_reverse (B : List (ℕ × ℕ)) (h : NetWF B) (S : ℕ) : net B (net B.reverse S) = S := by
  have := net_reverse_net B.reverse (netWF_reverse B h) S
  rwa [List.reverse_reverse] at this
theorem idx_of_perm {F : ℕ → ℕ} {f g : ℕ → ℕ} (hf : ∀ S i, (F S).testBit i = S.testBit (f i))
    (hg : ∀ S i, (F S).testBit i = S.testBit (g i)) (i : ℕ) : f i = g i := by
  have := (hf (2 ^ f i) i).symm.trans (hg (2 ^ f i) i)
  simp only [Nat.testBit_two_pow_self, Nat.testBit_two_pow] at this
  exact of_decide_eq_true this.symm
theorem netIdx_rev (B : List (ℕ × ℕ)) (h : NetWF B) (i : ℕ) :
    netIdx B.reverse (netIdx B i) = i := by
  have h1 : ∀ S j, (net B (net B.reverse S)).testBit j = S.testBit j := by
    intro S j; rw [net_net_reverse B h]
  have h2 : ∀ S j, (net B (net B.reverse S)).testBit j =
      S.testBit (netIdx B.reverse (netIdx B j)) := by
    intro S j; rw [testBit_net B h, testBit_net _ (netWF_reverse B h)]
  exact idx_of_perm (F := fun S => net B (net B.reverse S)) h2 h1 i
theorem netIdx_rev' (B : List (ℕ × ℕ)) (h : NetWF B) (i : ℕ) :
    netIdx B (netIdx B.reverse i) = i := by
  have := netIdx_rev B.reverse (netWF_reverse B h) i
  rwa [List.reverse_reverse] at this
theorem testBit_ones (w i : ℕ) : (ones w).testBit i = decide (i < w) := by
  unfold ones
  show ((1 <<< w) - 1).testBit i = _
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
theorem lt_of_testBit_lt {x p i : ℕ} (hx : x < 2 ^ p) (h : x.testBit i = true) : i < p := by
  by_contra hc
  rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num)
    (by omega : p ≤ i)))] at h
  exact absurd h (by simp)
theorem testBit_repF (x p : ℕ) (hx : x < 2 ^ p) :
    ∀ f r, r < 2 ^ f → ∀ i, (repF x p f r).testBit i = (decide (i < p * r) && x.testBit (i % p))
  | 0, r, hr, i => by
    have : r = 0 := by simpa using hr
    subst this; simp [repF]
  | f + 1, r, hr, i => by
    unfold repF
    by_cases h0 : r = 0
    · subst h0; simp
    rw [if_neg h0]
    have hr2 : r / 2 < 2 ^ f := by rw [pow_succ] at hr; omega
    have ih := testBit_repF x p hx f (r / 2) hr2
    set a := r / 2 with ha
    have hhh : ∀ j, (Nat.lor (repF x p f a) (Nat.shiftLeft (repF x p f a) (p * a))).testBit j =
        (decide (j < p * (2 * a)) && x.testBit (j % p)) := by
      intro j
      change ((repF x p f a) ||| ((repF x p f a) <<< (p * a))).testBit j = _
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, ih, ih]
      by_cases hj : j < p * a
      · have : j < p * (2 * a) := by nlinarith
        simp [hj, this]
      · have hj' : p * a ≤ j := by omega
        have hmod : (j - p * a) % p = j % p := by
          obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj'
          rw [Nat.add_sub_cancel_left, Nat.mul_comm, Nat.mul_add_mod_self_right]
        simp only [hj, decide_false, Bool.false_and, ge_iff_le, hj', decide_true, Bool.true_and,
          Bool.false_or, hmod]
        congr 1
        have e : p * (2 * a) = 2 * (p * a) := by ring
        apply decide_eq_decide.mpr; omega
    by_cases hodd : r % 2 = 1
    · rw [if_pos hodd]
      change ((Nat.lor (repF x p f a) (Nat.shiftLeft (repF x p f a) (p * a))) <<< p ||| x).testBit i = _
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, hhh]
      have hr' : r = 2 * a + 1 := by omega
      by_cases hip : i < p
      · have : i < p * r := by
          have e2 : p * r = 2 * (p * a) + p := by rw [hr']; ring
          omega
        simp [hip, this, Nat.mod_eq_of_lt hip]
      · have hxi : x.testBit i = false := by
          by_contra hc; exact hip (lt_of_testBit_lt hx (by simpa using hc))
        have hmod : (i - p) % p = i % p := by
          obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hip)
          rw [Nat.add_sub_cancel_left, Nat.add_mod_left]
        simp only [ge_iff_le, not_lt.mp hip, decide_true, Bool.true_and, hxi, Bool.or_false, hmod]
        congr 1
        have e : p * (2 * a) = 2 * (p * a) := by ring
        have e2 : p * r = 2 * (p * a) + p := by rw [hr']; ring
        apply decide_eq_decide.mpr; omega
    · rw [if_neg hodd]
      have hr' : r = 2 * a := by omega
      rw [hhh, hr']
theorem testBit_rep (x p r : ℕ) (hx : x < 2 ^ p) (hr : r < 2 ^ 64) (i : ℕ) :
    (rep x p r).testBit i = (decide (i < p * r) && x.testBit (i % p)) :=
  testBit_repF x p hx 64 r hr i
end FCT.Bulk
end

-- FCT.Bulk.Planes
section
namespace FCT.Bulk
def digit (i q : ℕ) : ℕ := i / 3 ^ q % 3
theorem digit_lt (i q : ℕ) : digit i q < 3 := Nat.mod_lt _ (by norm_num)
theorem pow3_lt_two_pow64 {m : ℕ} (hm : m ≤ 40) : 3 ^ m < 2 ^ 64 :=
  lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) hm) (by norm_num)
theorem testBit_plane {n q c : ℕ} (hn : n ≤ 40) (hq : q < n) (hc : c < 3) (i : ℕ) :
    (plane n q c).testBit i = decide (i < 3 ^ n ∧ digit i q = c) := by
  unfold plane
  have hx : Nat.shiftLeft (ones (3 ^ q)) (c * 3 ^ q) < 2 ^ (3 ^ (q + 1)) := by
    change ones (3 ^ q) <<< (c * 3 ^ q) < _
    rw [Nat.shiftLeft_eq]
    have h1 : ones (3 ^ q) < 2 ^ (3 ^ q) := by
      unfold ones; show (1 <<< 3 ^ q) - 1 < _
      rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.sub_lt (by positivity) one_pos
    calc ones (3 ^ q) * 2 ^ (c * 3 ^ q) < 2 ^ (3 ^ q) * 2 ^ (c * 3 ^ q) :=
          Nat.mul_lt_mul_of_pos_right h1 (by positivity)
      _ = 2 ^ ((c + 1) * 3 ^ q) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ (3 ^ (q + 1)) := Nat.pow_le_pow_right (by norm_num) (by
          rw [pow_succ, mul_comm (3 ^ q) 3]; exact Nat.mul_le_mul_right _ (by omega))
  rw [testBit_rep _ _ _ hx (pow3_lt_two_pow64 (by omega))]
  have hpow : 3 ^ (q + 1) * 3 ^ (n - (q + 1)) = 3 ^ n := by
    rw [← pow_add]; congr 1; omega
  rw [hpow]
  change (decide (i < 3 ^ n) && (ones (3 ^ q) <<< (c * 3 ^ q)).testBit (i % 3 ^ (q + 1))) = _
  rw [Nat.testBit_shiftLeft, testBit_ones]
  set m := i % 3 ^ (q + 1) with hm
  have hmq : m / 3 ^ q = digit i q := by
    rw [hm, pow_succ, Nat.mod_mul_right_div_self]; rfl
  have key : (decide (m ≥ c * 3 ^ q) && decide (m - c * 3 ^ q < 3 ^ q)) = decide (digit i q = c) := by
    rw [← hmq]
    have h3 : 0 < 3 ^ q := by positivity
    by_cases h1 : c * 3 ^ q ≤ m
    · by_cases h2 : m - c * 3 ^ q < 3 ^ q
      · have : m / 3 ^ q = c := by
          apply Nat.div_eq_of_lt_le h1
          have : (c + 1) * 3 ^ q = c * 3 ^ q + 3 ^ q := by ring
          omega
        simp [h1, h2, this]
      · have : m / 3 ^ q ≠ c := by
          intro he
          have := Nat.lt_mul_div_succ m h3
          rw [he] at this
          have : 3 ^ q * (c + 1) = c * 3 ^ q + 3 ^ q := by ring
          omega
        simp [h1, h2, this]
    · have : m / 3 ^ q ≠ c := by
        intro he
        have := Nat.div_mul_le_self m (3 ^ q)
        rw [he] at this
        omega
      simp [h1, this]
  rw [key]
  simp [Bool.decide_and]
theorem eq_of_digits : ∀ (n a b : ℕ), a < 3 ^ n → b < 3 ^ n → (∀ q < n, digit a q = digit b q) → a = b
  | 0, a, b, ha, hb, _ => by simp at ha hb; omega
  | n + 1, a, b, ha, hb, h => by
    have h0 := h 0 (by omega)
    simp only [digit, pow_zero, Nat.div_one] at h0
    have ih := eq_of_digits n (a / 3) (b / 3) (by rw [pow_succ] at ha; omega)
      (by rw [pow_succ] at hb; omega) (by
        intro q hq
        have := h (q + 1) (by omega)
        simp only [digit, pow_succ, ← Nat.div_div_eq_div_mul] at this ⊢
        rwa [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm (3 ^ q) 3,
          ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this)
    omega
theorem perm_of_planes {n : ℕ} (hn : n ≤ 40) {F : ℕ → ℕ} {f g : ℕ → ℕ}
    (hF : ∀ S i, (F S).testBit i = S.testBit (f i))
    (hall : F (ones (3 ^ n)) = ones (3 ^ n))
    (hg : ∀ i < 3 ^ n, g i < 3 ^ n)
    (hpl : ∀ q < n, ∀ c < 3, ∀ i < 3 ^ n, (F (plane n q c)).testBit i = decide (digit (g i) q = c)) :
    ∀ i < 3 ^ n, f i = g i := by
  intro i hi
  have hfi : f i < 3 ^ n := by
    have := hF (ones (3 ^ n)) i
    rw [hall, testBit_ones, testBit_ones] at this
    exact of_decide_eq_true (this.symm.trans (decide_eq_true hi))
  apply eq_of_digits n _ _ hfi (hg i hi)
  intro q hq
  have := hpl q hq (digit (g i) q) (digit_lt _ _) i hi
  rw [hF, testBit_plane hn hq (digit_lt _ _)] at this
  simp only [decide_true, decide_eq_true_eq] at this
  exact this.2
end FCT.Bulk
end

-- FCT.Bulk.Digits
section
namespace FCT.Bulk
def cnt (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => cnt i r + (if digit i r = 0 then 0 else 1)
def fromDigits (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => fromDigits f r + f r * 3 ^ r
theorem fromDigits_lt (f : ℕ → ℕ) (hf : ∀ q, f q < 3) : ∀ r, fromDigits f r < 3 ^ r
  | 0 => by simp [fromDigits]
  | r + 1 => by
    simp only [fromDigits, pow_succ]
    have := fromDigits_lt f hf r
    have h2 : f r ≤ 2 := by have := hf r; omega
    nlinarith
theorem digit_fromDigits (f : ℕ → ℕ) (hf : ∀ q, f q < 3) :
    ∀ r q, q < r → digit (fromDigits f r) q = f q
  | 0, q, h => absurd h (by omega)
  | r + 1, q, h => by
    simp only [fromDigits, digit]
    have hlt := fromDigits_lt f hf r
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hq | hq
    · have e : 3 ^ r = 3 ^ (r - q) * 3 ^ q := by rw [← pow_add]; congr 1; omega
      rw [e, ← mul_assoc, Nat.add_mul_div_right _ _ (by positivity)]
      have e2 : 3 ^ (r - q) = 3 * 3 ^ (r - q - 1) := by rw [← pow_succ']; congr 1; omega
      rw [e2, show f r * (3 * 3 ^ (r - q - 1)) = 3 * (f r * 3 ^ (r - q - 1)) by ring,
        Nat.add_mul_mod_self_left]
      exact digit_fromDigits f hf r q hq
    · subst hq
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add,
        Nat.mod_eq_of_lt (hf q)]
def togI (n s i : ℕ) : ℕ :=
  fromDigits (fun q => if digit i q ≠ 0 ∧ cnt i q + 1 = s then 3 - digit i q else digit i q) n
def togB (n j s i : ℕ) : ℕ := if cnt i n = j then togI n s i else i
theorem togI_digit_lt (i s q : ℕ) :
    (if digit i q ≠ 0 ∧ cnt i q + 1 = s then 3 - digit i q else digit i q) < 3 := by
  have := digit_lt i q
  split_ifs <;> omega
theorem togB_lt {n j s i : ℕ} (hi : i < 3 ^ n) : togB n j s i < 3 ^ n := by
  unfold togB togI; split_ifs
  · exact fromDigits_lt _ (fun q => togI_digit_lt i s q) n
  · exact hi
theorem digit_togB {n j s i q : ℕ} (hq : q < n) :
    digit (togB n j s i) q =
      if cnt i n = j ∧ digit i q ≠ 0 ∧ cnt i q + 1 = s then swapc (digit i q) else digit i q := by
  unfold togB togI
  have hd := digit_lt i q
  by_cases hj : cnt i n = j
  · rw [if_pos hj, digit_fromDigits _ (fun q => togI_digit_lt i s q) n q hq]
    by_cases h2 : digit i q ≠ 0 ∧ cnt i q + 1 = s
    · rw [if_pos h2, if_pos ⟨hj, h2⟩]
      have : digit i q = 1 ∨ digit i q = 2 := by omega
      rcases this with h | h <;> rw [h] <;> rfl
    · rw [if_neg h2, if_neg (fun h => h2 h.2)]
  · rw [if_neg hj, if_neg (fun h => hj h.1)]
def cntF (pl : ℕ → ℕ → ℕ) (all : ℕ) : ℕ → ℕ → ℕ
  | 0, t => if t = 0 then all else 0
  | r + 1, t => Nat.lor (Nat.land (cntF pl all r t) (pl r 0))
      (if t = 0 then 0 else Nat.land (cntF pl all r (t - 1)) (Nat.lor (pl r 1) (pl r 2)))
theorem cntF_zero_of_lt (pl : ℕ → ℕ → ℕ) (all : ℕ) : ∀ r t, r < t → cntF pl all r t = 0
  | 0, t, h => by simp [cntF]; omega
  | r + 1, t, h => by
    simp only [cntF]
    rw [cntF_zero_of_lt pl all r t (by omega), if_neg (by omega),
      cntF_zero_of_lt pl all r (t - 1) (by omega)]
    change ((0 : ℕ) &&& _) ||| ((0 : ℕ) &&& _) = 0; simp
theorem cntPl_getD (pl : ℕ → ℕ → ℕ) (all : ℕ) : ∀ r t, (cntPl pl all r).getD t 0 = cntF pl all r t
  | 0, t => by
    rcases t with _ | t <;> simp [cntPl, cntF]
  | r + 1, t => by
    simp only [cntPl, cntF]
    by_cases ht : t < r + 2
    · rw [List.getD_eq_getElem _ _ (by simp [ht])]
      simp only [List.getElem_map, List.getElem_range]
      rw [cntPl_getD pl all r t, cntPl_getD pl all r (t - 1)]
    · rw [List.getD_eq_default _ _ (by simp; omega)]
      rw [cntF_zero_of_lt pl all r t (by omega), if_neg (by omega),
        cntF_zero_of_lt pl all r (t - 1) (by omega)]
      change 0 = ((0 : ℕ) &&& _) ||| ((0 : ℕ) &&& _); simp
theorem cnt_le (i : ℕ) : ∀ r, cnt i r ≤ r
  | 0 => le_rfl
  | r + 1 => by simp only [cnt]; have := cnt_le i r; split_ifs <;> omega
theorem testBit_cntF {n : ℕ} (hn : n ≤ 40) (i : ℕ) :
    ∀ r, r ≤ n → ∀ t, (cntF (plane n) (ones (3 ^ n)) r t).testBit i =
      decide (i < 3 ^ n ∧ cnt i r = t)
  | 0, _, t => by
    simp only [cntF, cnt]
    split_ifs with h
    · subst h; rw [testBit_ones]; simp
    · simp [Nat.zero_testBit, Ne.symm h]
  | r + 1, hr, t => by
    simp only [cntF]
    have ih := testBit_cntF hn i r (by omega)
    have p0 := testBit_plane hn (show r < n by omega) (show 0 < 3 by norm_num) i
    have p1 := testBit_plane hn (show r < n by omega) (show 1 < 3 by norm_num) i
    have p2 := testBit_plane hn (show r < n by omega) (show 2 < 3 by norm_num) i
    have hd := digit_lt i r
    by_cases ht : t = 0
    · subst ht
      simp only [ite_true]
      change ((cntF _ _ r 0 &&& plane n r 0) ||| 0).testBit i = _
      rw [Nat.testBit_or, Nat.testBit_and, ih, p0, Nat.zero_testBit]
      simp only [cnt]
      by_cases hi : i < 3 ^ n
      · by_cases h0 : digit i r = 0 <;> simp [hi, h0]
      · simp [hi]
    · rw [if_neg ht]
      change ((cntF _ _ r t &&& plane n r 0) |||
          (cntF _ _ r (t - 1) &&& (plane n r 1 ||| plane n r 2))).testBit i = _
      rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, Nat.testBit_or, ih, ih, p0, p1, p2]
      simp only [cnt]
      by_cases hi : i < 3 ^ n
      · by_cases h0 : digit i r = 0
        · simp [hi, h0]
        · have : digit i r = 1 ∨ digit i r = 2 := by omega
          rcases this with h | h <;> simp [hi, h] <;> omega
      · simp [hi]
section perm
variable {F : ℕ → ℕ} {f : ℕ → ℕ} (hF : ∀ S i, (F S).testBit i = S.testBit (f i))
include hF
theorem perm_land (a b : ℕ) : F (Nat.land a b) = Nat.land (F a) (F b) := by
  apply Nat.eq_of_testBit_eq; intro i
  change (F (a &&& b)).testBit i = ((F a) &&& (F b)).testBit i
  rw [hF, Nat.testBit_and, Nat.testBit_and, hF, hF]
theorem perm_lor (a b : ℕ) : F (Nat.lor a b) = Nat.lor (F a) (F b) := by
  apply Nat.eq_of_testBit_eq; intro i
  change (F (a ||| b)).testBit i = ((F a) ||| (F b)).testBit i
  rw [hF, Nat.testBit_or, Nat.testBit_or, hF, hF]
theorem perm_xor (a b : ℕ) : F (Nat.xor a b) = Nat.xor (F a) (F b) := by
  apply Nat.eq_of_testBit_eq; intro i
  change (F (a ^^^ b)).testBit i = ((F a) ^^^ (F b)).testBit i
  rw [hF, Nat.testBit_xor, Nat.testBit_xor, hF, hF]
theorem perm_zero : F 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [hF]; simp
theorem perm_diff (a b : ℕ) : F (diff a b) = diff (F a) (F b) := by
  unfold diff; rw [perm_xor hF, perm_land hF]
theorem perm_cntF (pl : ℕ → ℕ → ℕ) (all : ℕ) :
    ∀ r t, F (cntF pl all r t) = cntF (fun q c => F (pl q c)) (F all) r t
  | 0, t => by simp only [cntF]; split_ifs; rfl; exact perm_zero hF
  | r + 1, t => by
    simp only [cntF]
    rw [perm_lor hF, perm_land hF, perm_cntF pl all r t]
    split_ifs
    · rw [perm_zero hF]
    · rw [perm_land hF, perm_lor hF, perm_cntF pl all r (t - 1)]
end perm
end FCT.Bulk
end

-- FCT.Bulk.Stacked
section
namespace FCT.Bulk
theorem testBit_eform {n : ℕ} (hn : n ≤ 40) {j s q c : ℕ} (hs : 1 ≤ s) (hq : q < n) (hc : c < 3)
    (i : ℕ) : (eform (plane n) (ones (3 ^ n)) n j s q c).testBit i =
      decide (i < 3 ^ n ∧ digit (togB n j s i) q = c) := by
  unfold eform
  simp only [cntPl_getD]
  change ((plane n q c ^^^ (plane n q c &&& ((cntF _ _ n j) &&& ((plane n q 1 ||| plane n q 2) &&&
      cntF _ _ q (s - 1))))) ||| (plane n q (swapc c) &&& ((cntF _ _ n j) &&&
      ((plane n q 1 ||| plane n q 2) &&& cntF _ _ q (s - 1))))).testBit i = _
  have hsc : swapc c < 3 := by unfold swapc; split <;> omega
  simp only [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, testBit_plane hn hq hc,
    testBit_plane hn hq hsc, testBit_plane hn hq (show 1 < 3 by norm_num),
    testBit_plane hn hq (show 2 < 3 by norm_num), testBit_cntF hn i n le_rfl,
    testBit_cntF hn i q (le_of_lt hq), digit_togB hq]
  have hd := digit_lt i q
  by_cases hi : i < 3 ^ n
  · simp only [hi, true_and]
    by_cases hj : cnt i n = j
    · by_cases hz : digit i q = 0
      · simp [hj, hz]
      · by_cases hk : cnt i q = s - 1
        · have hk' : cnt i q + 1 = s := by omega
          have h12 : digit i q = 1 ∨ digit i q = 2 := by omega
          rcases h12 with h | h <;> rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl <;>
            simp [hj, h, hk, swapc, Nat.sub_add_cancel hs]
        · have hk' : ¬ cnt i q + 1 = s := by omega
          simp [hj, hz, hk, hk']
    · simp [hj]
  · simp [hi]
theorem testBit_region (n j i : ℕ) :
    (region n j).testBit i = decide (off n j ≤ i ∧ i < off n j + bsize n j) := by
  unfold region
  change (ones (bsize n j) <<< off n j).testBit i = _
  rw [Nat.testBit_shiftLeft, testBit_ones]
  by_cases h : off n j ≤ i
  · simp [h]; omega
  · simp [h]
theorem testBit_getBlk (n j X b : ℕ) :
    (getBlk n j X).testBit b = (decide (b < bsize n j) && X.testBit (off n j + b)) := by
  unfold getBlk
  change ((X >>> off n j) &&& ones (bsize n j)).testBit b = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_ones, Bool.and_comm]
def tfIdx (n j s i : ℕ) : ℕ :=
  if off n j ≤ i ∧ i < off n j + bsize n j then
    off n j + dsIdx (ch n j * 2 ^ (s - 1)) (ymask n j s) (i - off n j)
  else i
theorem dsIdx_lt {d M b w : ℕ} (_hM : M < 2 ^ w) (hMd : M <<< d < 2 ^ w) (hb : b < w) :
    dsIdx d M b < w := by
  unfold dsIdx
  split_ifs with h1 h2
  · have : (M <<< d).testBit (b + d) = true := by
      rw [Nat.testBit_shiftLeft]; simp [h1]
    exact lt_of_testBit_lt hMd this
  · omega
  · exact hb
theorem dsIdx_ge {d M b w : ℕ} (hMd : M <<< d < 2 ^ w) (hb : w ≤ b) : dsIdx d M b = b := by
  unfold dsIdx
  have hM : M < 2 ^ w := lt_of_le_of_lt (by
    rw [Nat.shiftLeft_eq]; exact Nat.le_mul_of_pos_right _ (by positivity)) hMd
  split_ifs with h1 h2
  · exact absurd (lt_of_testBit_lt hM h1) (by omega)
  · obtain ⟨hd, hm⟩ := h2
    have : (M <<< d).testBit b = true := by
      rw [Nat.testBit_shiftLeft]; simp [hd, hm]
    exact absurd (lt_of_testBit_lt hMd this) (by omega)
  · rfl
theorem testBit_togF {n j s : ℕ} (hsj : s ≤ j)
    (hwf : WF (ch n j * 2 ^ (s - 1)) (ymask n j s))
    (hrng : ymask n j s <<< (ch n j * 2 ^ (s - 1)) < 2 ^ bsize n j) (X i : ℕ) :
    (togF n j s X).testBit i = X.testBit (tfIdx n j s i) := by
  have hM : ymask n j s < 2 ^ bsize n j := lt_of_le_of_lt (by
    rw [Nat.shiftLeft_eq]; exact Nat.le_mul_of_pos_right _ (by positivity)) hrng
  unfold togF tog
  have hb : Nat.ble s j = true := Nat.ble_eq.mpr hsj
  simp only [hb]
  change ((X ^^^ (X &&& region n j)) ||| (dswap (getBlk n j X) _ _ <<< off n j)).testBit i = _
  rw [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, testBit_region, Nat.testBit_shiftLeft]
  unfold tfIdx
  by_cases hr : off n j ≤ i ∧ i < off n j + bsize n j
  · rw [if_pos hr]
    simp only [hr, decide_true,
      Bool.true_and]
    rw [testBit_dswap hwf, testBit_getBlk]
    have := dsIdx_lt (b := i - off n j) hM hrng (by omega)
    simp [this]
  · rw [if_neg hr]
    simp only [hr, decide_false, Bool.and_false, Bool.xor_false]
    by_cases h1 : off n j ≤ i
    · have h2 : bsize n j ≤ i - off n j := by omega
      simp only [ge_iff_le, h1, decide_true, Bool.true_and]
      rw [testBit_dswap hwf, dsIdx_ge hrng h2, testBit_getBlk]
      simp [show ¬ (i - off n j < bsize n j) by omega]
    · simp [h1]
theorem cntF_congr {pl pl' : ℕ → ℕ → ℕ} (all : ℕ) {n : ℕ}
    (h : ∀ q < n, ∀ c < 3, pl q c = pl' q c) : ∀ r, r ≤ n → ∀ t, cntF pl all r t = cntF pl' all r t
  | 0, _, t => rfl
  | r + 1, hr, t => by
    simp only [cntF]
    rw [cntF_congr all h r (by omega), cntF_congr all h r (by omega),
      h r (by omega) 0 (by norm_num), h r (by omega) 1 (by norm_num), h r (by omega) 2 (by norm_num)]
theorem eform_congr {pl pl' : ℕ → ℕ → ℕ} {all n : ℕ} (h : ∀ q < n, ∀ c < 3, pl q c = pl' q c)
    {j s q c : ℕ} (hq : q < n) (hc : c < 3) : eform pl all n j s q c = eform pl' all n j s q c := by
  have hsc : swapc c < 3 := by unfold swapc; split <;> omega
  unfold eform
  simp only [cntPl_getD]
  rw [cntF_congr all h n le_rfl, cntF_congr all h q (le_of_lt hq), h q hq c hc, h q hq _ hsc,
    h q hq 1 (by norm_num), h q hq 2 (by norm_num)]
theorem perm_eform {F : ℕ → ℕ} {f : ℕ → ℕ} (hF : ∀ S i, (F S).testBit i = S.testBit (f i))
    (pl : ℕ → ℕ → ℕ) (all n j s q c : ℕ) :
    F (eform pl all n j s q c) = eform (fun q c => F (pl q c)) (F all) n j s q c := by
  unfold eform
  simp only [cntPl_getD]
  simp only [perm_lor hF, perm_diff hF, perm_land hF, perm_cntF hF]
section layout
variable {n : ℕ} (hn : n ≤ 40) {B : List (ℕ × ℕ)} (hB : NetWF B) {Q : ℕ → ℕ → ℕ} {Qall : ℕ}
  (hQ : ∀ q < n, ∀ c < 3, net B (plane n q c) = Q q c) (hA : net B (ones (3 ^ n)) = Qall)
include hn hB hQ hA
abbrev beta (B : List (ℕ × ℕ)) (i : ℕ) : ℕ := netIdx B.reverse i
theorem testBit_net_beta (X i : ℕ) : (net B X).testBit (beta B i) = X.testBit i := by
  rw [testBit_net B hB, netIdx_rev' B hB]
theorem tf_beta {j s : ℕ} (hok : togOK Q Qall n j s = true) :
    ∀ i < 3 ^ n, tfIdx n j s (beta B i) = beta B (togB n j s i) := by
  simp only [togOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.beq_eq,
    Nat.ble_eq, Nat.blt_eq] at hok
  obtain ⟨⟨⟨⟨⟨hs1, hsj⟩, hwf⟩, hrng⟩, hall⟩, hpl⟩ := hok
  have hT := testBit_togF hsj hwf hrng
  let F : ℕ → ℕ := fun X => net B.reverse (togF n j s (net B X))
  have hF : ∀ S i, (F S).testBit i = S.testBit (netIdx B (tfIdx n j s (netIdx B.reverse i))) := by
    intro S i
    simp only [F]
    rw [testBit_net _ (netWF_reverse B hB), hT, testBit_net B hB]
  have hall' : F (ones (3 ^ n)) = ones (3 ^ n) := by
    simp only [F]; rw [hA, hall, ← hA, net_reverse_net B hB]
  have key := perm_of_planes hn hF hall' (g := togB n j s) (fun i hi => togB_lt hi) (by
    intro q hq c hc i hi
    simp only [F]
    rw [hQ q hq c hc, hpl q hq c hc]
    have e1 : eform Q Qall n j s q c = net B (eform (plane n) (ones (3 ^ n)) n j s q c) := by
      rw [perm_eform (testBit_net B hB), hA]
      exact eform_congr (fun q hq c hc => (hQ q hq c hc).symm) hq hc
    rw [e1, net_reverse_net B hB, testBit_eform hn hs1 hq hc]
    simp [hi])
  intro i hi
  have := congrArg (netIdx B.reverse) (key i hi)
  rwa [netIdx_rev B hB] at this
theorem beta_region {j : ℕ} (hreg : regOK Q Qall n j = true) :
    ∀ i < 3 ^ n, (off n j ≤ beta B i ∧ beta B i < off n j + bsize n j) ↔ cnt i n = j := by
  simp only [regOK, Nat.beq_eq] at hreg
  intro i hi
  have e : cntF Q Qall n j = net B (cntF (plane n) (ones (3 ^ n)) n j) := by
    rw [perm_cntF (testBit_net B hB), hA]
    exact cntF_congr Qall (fun q hq c hc => (hQ q hq c hc).symm) n le_rfl j
  have := congrArg (fun X => X.testBit (beta B i)) hreg
  rw [cntPl_getD, e, testBit_net_beta hn hB hQ hA, testBit_cntF hn i n le_rfl] at this
  change (Qall &&& region n j).testBit (beta B i) = _ at this
  rw [Nat.testBit_and, ← hA, testBit_net_beta hn hB hQ hA, testBit_ones, testBit_region] at this
  simp only [hi, decide_true, Bool.true_and, true_and] at this
  exact decide_eq_decide.mp this
end layout
end FCT.Bulk
end

-- FCT.Bulk.Sat
section
namespace FCT.Bulk
theorem digit_togB_ne_zero {n j s i q : ℕ} (hq : q < n) :
    digit (togB n j s i) q = 0 ↔ digit i q = 0 := by
  rw [digit_togB hq]
  have := digit_lt i q
  split_ifs with h
  · have h12 : digit i q = 1 ∨ digit i q = 2 := by omega
    rcases h12 with h' | h' <;> rw [h'] <;> simp [swapc] <;> omega
  · rfl
theorem cnt_togB {n j s i : ℕ} : ∀ r, r ≤ n → cnt (togB n j s i) r = cnt i r
  | 0, _ => rfl
  | r + 1, hr => by
    simp only [cnt]
    rw [cnt_togB r (by omega)]
    by_cases h : digit i r = 0
    · rw [if_pos h, if_pos ((digit_togB_ne_zero (by omega)).mpr h)]
    · rw [if_neg h, if_neg (fun h' => h ((digit_togB_ne_zero (by omega)).mp h'))]
theorem togB_comm {n j s t i : ℕ} (hi : i < 3 ^ n) :
    togB n j s (togB n j t i) = togB n j t (togB n j s i) := by
  apply eq_of_digits n _ _ (togB_lt (togB_lt hi)) (togB_lt (togB_lt hi))
  intro q hq
  rw [digit_togB hq, digit_togB hq, digit_togB hq, digit_togB hq, cnt_togB n le_rfl,
    cnt_togB n le_rfl, cnt_togB q (le_of_lt hq), cnt_togB q (le_of_lt hq)]
  simp only [ne_eq]
  split_ifs <;> first | rfl | omega
def gW (n j : ℕ) : List ℕ → ℕ → ℕ
  | [], i => i
  | s :: T, i => togB n j s (gW n j T i)
theorem gW_lt {n j : ℕ} : ∀ (T : List ℕ) {i : ℕ}, i < 3 ^ n → gW n j T i < 3 ^ n
  | [], _, hi => hi
  | _ :: T, _, hi => togB_lt (gW_lt T hi)
theorem cnt_gW {n j : ℕ} : ∀ (T : List ℕ) (i : ℕ), cnt (gW n j T i) n = cnt i n
  | [], _ => rfl
  | _ :: T, i => by simp only [gW]; rw [cnt_togB n le_rfl, cnt_gW T i]
theorem gW_togB {n j s : ℕ} : ∀ (T : List ℕ) {i : ℕ}, i < 3 ^ n →
    gW n j T (togB n j s i) = togB n j s (gW n j T i)
  | [], _, _ => rfl
  | t :: T, i, hi => by
    simp only [gW]; rw [gW_togB T hi, togB_comm (gW_lt T hi)]
theorem gW_comm {n j : ℕ} (T : List ℕ) : ∀ (U : List ℕ) {i : ℕ}, i < 3 ^ n →
    gW n j T (gW n j U i) = gW n j U (gW n j T i)
  | [], _, _ => rfl
  | s :: U, i, hi => by
    simp only [gW]; rw [gW_togB T (gW_lt U hi), gW_comm T U hi]
def RW (n j : ℕ) : List (List ℕ) → ℕ → ℕ → Prop
  | [], i, i' => i' = i
  | T :: G, i, i' => RW n j G i i' ∨ RW n j G (gW n j T i) i'
theorem RW_lt {n j : ℕ} : ∀ (G : List (List ℕ)) {i i' : ℕ}, i < 3 ^ n → RW n j G i i' → i' < 3 ^ n
  | [], _, _, hi, h => by simp only [RW] at h; rw [h]; exact hi
  | T :: G, _, _, hi, h => h.elim (RW_lt G hi) (RW_lt G (gW_lt T hi))
theorem RW_gW {n j : ℕ} (T : List ℕ) : ∀ (G : List (List ℕ)) {i i' : ℕ}, i < 3 ^ n →
    (RW n j G (gW n j T i) i' ↔ ∃ i'', RW n j G i i'' ∧ i' = gW n j T i'')
  | [], i, i', _ => by simp [RW]
  | U :: G, i, i', hi => by
    simp only [RW]
    rw [RW_gW T G hi, gW_comm U T hi, RW_gW T G (gW_lt U hi)]
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨x, Or.inl hx, rfl⟩
      · exact ⟨x, Or.inr hx, rfl⟩
    · rintro ⟨x, hx | hx, rfl⟩
      · exact Or.inl ⟨x, hx, rfl⟩
      · exact Or.inr ⟨x, hx, rfl⟩
theorem cnt_RW {n j : ℕ} : ∀ (G : List (List ℕ)) {i i' : ℕ}, RW n j G i i' → cnt i' n = cnt i n
  | [], _, _, h => by simp only [RW] at h; rw [h]
  | T :: G, i, _, h => h.elim (cnt_RW G) (fun h => (cnt_RW G h).trans (cnt_gW T i))
section layout
variable {n : ℕ} (hn : n ≤ 40) {B : List (ℕ × ℕ)} (hB : NetWF B) {Q : ℕ → ℕ → ℕ} {Qall : ℕ}
  (hQ : ∀ q < n, ∀ c < 3, net B (plane n q c) = Q q c) (hA : net B (ones (3 ^ n)) = Qall)
include hn hB hQ hA
abbrev loc (B : List (ℕ × ℕ)) (n j i : ℕ) : ℕ := beta B i - off n j
def BlockOK (Q : ℕ → ℕ → ℕ) (Qall n j : ℕ) : Prop :=
  regOK Q Qall n j = true ∧ ∀ s, 1 ≤ s → s ≤ j → togOK Q Qall n j s = true
omit hn hB hQ hA in
theorem testBit_tog_of_gt {n j s : ℕ} (h : j < s) (S b : ℕ) : (tog n j s S).testBit b = S.testBit b := by
  unfold tog
  have : Nat.ble s j = false := by
    rw [Bool.eq_false_iff]; intro h'; rw [Nat.ble_eq] at h'; omega
  simp [this]
omit hn hB hQ hA in
theorem cnt_mono (i : ℕ) : ∀ {r r'}, r ≤ r' → cnt i r ≤ cnt i r'
  | r, 0, h => by rw [Nat.le_zero.mp h]
  | r, r' + 1, h => by
    rcases Nat.lt_or_ge r (r' + 1) with h' | h'
    · have := cnt_mono i (show r ≤ r' by omega); simp only [cnt]; split_ifs <;> omega
    · rw [show r = r' + 1 by omega]
omit hn hB hQ hA in
theorem togB_of_gt {j s i : ℕ} (hi : i < 3 ^ n) (hj : cnt i n = j) (h : j < s) : togB n j s i = i := by
  apply eq_of_digits n _ _ (togB_lt hi) hi
  intro q hq
  rw [digit_togB hq, if_neg]
  rintro ⟨-, hz, hc⟩
  have h1 : cnt i (q + 1) ≤ cnt i n := cnt_mono i (by omega)
  simp only [cnt, if_neg hz] at h1
  omega
omit hn hB hQ hA in
theorem RW_refl {j : ℕ} (i : ℕ) : ∀ (G : List (List ℕ)), RW n j G i i
  | [] => rfl
  | _ :: G => Or.inl (RW_refl i G)
theorem loc_lt {j i : ℕ} (hreg : regOK Q Qall n j = true) (hi : i < 3 ^ n) (hj : cnt i n = j) :
    off n j ≤ beta B i ∧ loc B n j i < bsize n j := by
  have := (beta_region hn hB hQ hA hreg i hi).mpr hj
  exact ⟨this.1, by simp only [loc]; omega⟩
theorem testBit_tog_loc {j s : ℕ} (hok : BlockOK Q Qall n j) (hs : 1 ≤ s) {i : ℕ}
    (hi : i < 3 ^ n) (hj : cnt i n = j) (S : ℕ) :
    (tog n j s S).testBit (loc B n j i) = S.testBit (loc B n j (togB n j s i)) := by
  by_cases hsj : s ≤ j
  · have ht := hok.2 s hs hsj
    have hfb := tf_beta hn hB hQ hA ht i hi
    have hreg := (beta_region hn hB hQ hA hok.1 i hi).mpr hj
    have ht' := ht
    simp only [togOK, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at ht'
    have hwf : WF (ch n j * 2 ^ (s - 1)) (ymask n j s) := ht'.1.1.1.2
    unfold tog
    have : Nat.ble s j = true := Nat.ble_eq.mpr hsj
    simp only [this]
    rw [testBit_dswap hwf]
    unfold tfIdx at hfb
    rw [if_pos hreg] at hfb
    simp only [loc]
    congr 1
    omega
  · rw [testBit_tog_of_gt (by omega), togB_of_gt hi hj (by omega)]
theorem testBit_gapp_loc {j : ℕ} (hok : BlockOK Q Qall n j) :
    ∀ (T : List ℕ), (∀ s ∈ T, 1 ≤ s) → ∀ {i : ℕ}, i < 3 ^ n → cnt i n = j → ∀ S,
      (gapp n j T S).testBit (loc B n j i) = S.testBit (loc B n j (gW n j T i))
  | [], _, _, _, _, S => rfl
  | s :: T, hT, i, hi, hj, S => by
    simp only [gapp, gW]
    rw [testBit_gapp_loc hok T (fun s hs => hT s (List.mem_cons_of_mem _ hs)) hi hj,
      testBit_tog_loc hn hB hQ hA hok (hT s (List.mem_cons_self ..)) (gW_lt T hi)
        ((cnt_gW T i).trans hj)]
theorem sat_spec {j : ℕ} (hok : BlockOK Q Qall n j) :
    ∀ (G : List (List ℕ)), (∀ T ∈ G, ∀ s ∈ T, 1 ≤ s) → ∀ {i : ℕ}, i < 3 ^ n → cnt i n = j → ∀ S,
      (sat n j G S).testBit (loc B n j i) = true ↔
        ∀ i', RW n j G i i' → S.testBit (loc B n j i') = true
  | [], _, i, _, _, S => by simp [sat, RW]
  | T :: G, hG, i, hi, hj, S => by
    simp only [sat]
    have hT : ∀ s ∈ T, 1 ≤ s := hG T (List.mem_cons_self ..)
    have hG' : ∀ T ∈ G, ∀ s ∈ T, 1 ≤ s := fun T h => hG T (List.mem_cons_of_mem _ h)
    by_cases h0 : S = 0
    · subst h0
      simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff, not_forall]
      exact ⟨i, Or.inl (RW_refl i G), by simp⟩
    · have : Nat.beq S 0 = false := by rw [Bool.eq_false_iff, Ne, Nat.beq_eq]; exact h0
      rw [this]
      simp only
      rw [sat_spec hok G hG' hi hj]
      simp only [RW]
      constructor
      · intro h i' hi'
        rcases hi' with hi' | hi'
        · have := h i' hi'
          change (S &&& gapp n j T S).testBit _ = true at this
          rw [Nat.testBit_and] at this
          exact (Bool.and_eq_true _ _).mp this |>.1
        · obtain ⟨x, hx, rfl⟩ := (RW_gW T G hi).mp hi'
          have := h x hx
          change (S &&& gapp n j T S).testBit _ = true at this
          rw [Nat.testBit_and, testBit_gapp_loc hn hB hQ hA hok T hT (RW_lt G hi hx)
            ((cnt_RW G hx).trans hj)] at this
          exact (Bool.and_eq_true _ _).mp this |>.2
      · intro h i' hi'
        change (S &&& gapp n j T S).testBit _ = true
        rw [Nat.testBit_and, testBit_gapp_loc hn hB hQ hA hok T hT (RW_lt G hi hi')
          ((cnt_RW G hi').trans hj)]
        exact (Bool.and_eq_true _ _).mpr ⟨h i' (Or.inl hi'),
          h _ (Or.inr ((RW_gW T G hi).mpr ⟨i', hi', rfl⟩))⟩
omit hn hB hQ hA in
theorem testBit_stay (j X b : ℕ) : ∀ (Gs : List (List (List ℕ))),
    (stay n j X Gs).testBit b = true ↔ ∃ G ∈ Gs, (sat n j G X).testBit b = true
  | [] => by simp [stay]
  | G :: Gs => by
    simp only [stay]
    change (sat n j G X ||| stay n j X Gs).testBit b = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, testBit_stay j X b Gs]
    simp
end layout
end FCT.Bulk
end

-- FCT.Bulk.Round
section
namespace FCT.Bulk
theorem testBit_diff (a b i : ℕ) : (diff a b).testBit i = (a.testBit i && !b.testBit i) := by
  unfold diff
  change (a ^^^ (a &&& b)).testBit i = _
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem fromDigits_congr (f g : ℕ → ℕ) : ∀ r, (∀ q < r, f q = g q) → fromDigits f r = fromDigits g r
  | 0, _ => rfl
  | r + 1, h => by
    simp only [fromDigits]; rw [fromDigits_congr f g r (fun q hq => h q (by omega)), h r (by omega)]
def rl (n : ℕ) (π : ℕ → ℕ) (i : ℕ) : ℕ := fromDigits (fun q => π (digit i q)) n
theorem swp_lt {a b c : ℕ} (ha : a < 3) (hb : b < 3) (hc : c < 3) : swp a b c < 3 := by
  unfold swp; split_ifs <;> omega
theorem swp_swp {a b c : ℕ} : swp a b (swp a b c) = c := by
  unfold swp; split_ifs <;> omega
def trIdx (n a b : ℕ) : ℕ → ℕ → ℕ
  | 0, i => i
  | q + 1, i => dsIdx ((b - a) * 3 ^ q) (plane n q a) (trIdx n a b q i)
theorem testBit_trAll {n a b : ℕ} (hwf : ∀ q < n, WF ((b - a) * 3 ^ q) (plane n q a)) :
    ∀ q, q ≤ n → ∀ S i, (trAll n a b q S).testBit i = S.testBit (trIdx n a b q i)
  | 0, _, S, i => rfl
  | q + 1, hq, S, i => by
    simp only [trAll, trIdx]
    rw [testBit_trAll hwf q (by omega), trq, testBit_dswap (hwf q (by omega))]
theorem trAll_spec {n a b : ℕ} (hn : n ≤ 40) (ha : a < 3) (hb : b < 3) (hok : trOK n a b = true) :
    ∀ S, ∀ i < 3 ^ n, (trAll n a b n S).testBit i = S.testBit (rl n (swp a b) i) := by
  simp only [trOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.beq_eq] at hok
  obtain ⟨⟨hwf, hall⟩, hpl⟩ := hok
  have hT := testBit_trAll (n := n) (a := a) (b := b) hwf n le_rfl
  have key := perm_of_planes hn hT hall (g := rl n (swp a b))
    (fun i _ => fromDigits_lt _ (fun q => swp_lt ha hb (digit_lt _ _)) n) (by
      intro q hq c hc i hi
      rw [hpl q hq c hc, testBit_plane hn hq (swp_lt ha hb hc)]
      unfold rl
      rw [digit_fromDigits _ (fun q => swp_lt ha hb (digit_lt _ _)) n q hq]
      simp only [hi, true_and]
      apply decide_eq_decide.mpr
      constructor
      · intro h; rw [h, swp_swp]
      · intro h; rw [← h, swp_swp])
  intro S i hi
  rw [hT, key i hi]
theorem clos_spec {n : ℕ} (hn : n ≤ 40) (hok : closOK n = true) (S : ℕ) {i : ℕ} (hi : i < 3 ^ n)
    (h : (clos n S).testBit i = true) : ∃ π : ℕ → ℕ, (∀ c < 3, π c < 3) ∧
      (∀ c < 3, ∀ c' < 3, π c = π c' → c = c') ∧ S.testBit (rl n π i) = true := by
  simp only [closOK, Bool.and_eq_true] at hok
  obtain ⟨⟨h12, h01⟩, h02⟩ := hok
  have ht12 := trAll_spec hn (by norm_num) (by norm_num) h12
  have ht01 := trAll_spec hn (by norm_num) (by norm_num) h01
  have ht02 := trAll_spec hn (by norm_num) (by norm_num) h02
  have hrl : ∀ {a b : ℕ}, a < 3 → b < 3 → ∀ i, rl n (swp a b) i < 3 ^ n :=
    fun ha hb i => fromDigits_lt _ (fun q => swp_lt ha hb (digit_lt _ _)) n
  have inj : ∀ {a b : ℕ}, ∀ c < 3, ∀ c' < 3, swp a b c = swp a b c' → c = c' := by
    intro a b c _ c' _ h
    have := congrArg (swp a b) h; rwa [swp_swp, swp_swp] at this
  have comp : ∀ {a b a' b' : ℕ}, a' < 3 → b' < 3 → ∀ i,
      rl n (swp a b) (rl n (swp a' b') i) = rl n (fun c => swp a b (swp a' b' c)) i := by
    intro a b a' b' ha' hb' i
    unfold rl
    exact fromDigits_congr _ _ n (fun q hq => by
      rw [digit_fromDigits _ (fun q => swp_lt ha' hb' (digit_lt _ _)) n q hq])
  have bij1 : ∀ {a b : ℕ}, a < 3 → b < 3 →
      (∀ c < 3, swp a b c < 3) ∧ (∀ c < 3, ∀ c' < 3, swp a b c = swp a b c' → c = c') :=
    fun ha hb => ⟨fun c hc => swp_lt ha hb hc, inj⟩
  have bij2 : ∀ {a b a' b' : ℕ}, a < 3 → b < 3 → a' < 3 → b' < 3 →
      (∀ c < 3, swp a b (swp a' b' c) < 3) ∧
      (∀ c < 3, ∀ c' < 3, swp a b (swp a' b' c) = swp a b (swp a' b' c') → c = c') :=
    fun ha hb ha' hb' => ⟨fun c hc => swp_lt ha hb (swp_lt ha' hb' hc), fun c hc c' hc' h =>
      inj c hc c' hc' (inj _ (swp_lt ha' hb' hc) _ (swp_lt ha' hb' hc') h)⟩
  unfold clos at h
  change (((S ||| trAll n 1 2 n S) ||| trAll n 0 1 n (S ||| trAll n 1 2 n S)) |||
    trAll n 0 2 n (S ||| trAll n 1 2 n S)).testBit i = true at h
  simp only [Nat.testBit_or, Bool.or_eq_true] at h
  rw [ht01 _ i hi, ht02 _ i hi, Nat.testBit_or, Nat.testBit_or, ht12 _ i hi,
    ht12 _ _ (hrl (by norm_num) (by norm_num) i), ht12 _ _ (hrl (by norm_num) (by norm_num) i),
    comp (by norm_num) (by norm_num), comp (by norm_num) (by norm_num)] at h
  simp only [Bool.or_eq_true] at h
  rcases h with ((h | h) | h | h) | h | h
  · exact ⟨id, fun c hc => hc, fun c _ c' _ h => h, by
      have : rl n id i = i := by
        unfold rl
        exact eq_of_digits n _ _ (fromDigits_lt _ (fun q => digit_lt i q) n) hi (fun q hq =>
          digit_fromDigits (fun q => id (digit i q)) (fun q => digit_lt i q) n q hq)
      rw [this]; exact h⟩
  · exact ⟨_, (bij1 (by norm_num) (by norm_num)).1, (bij1 (by norm_num) (by norm_num)).2, h⟩
  · exact ⟨_, (bij1 (by norm_num) (by norm_num)).1, (bij1 (by norm_num) (by norm_num)).2, h⟩
  · exact ⟨_, (bij2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1,
      (bij2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2, h⟩
  · exact ⟨_, (bij1 (by norm_num) (by norm_num)).1, (bij1 (by norm_num) (by norm_num)).2, h⟩
  · exact ⟨_, (bij2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1,
      (bij2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2, h⟩
section layout
variable {n : ℕ} (hn : n ≤ 40) {B : List (ℕ × ℕ)} (hB : NetWF B) {Q : ℕ → ℕ → ℕ} {Qall : ℕ}
  (hQ : ∀ q < n, ∀ c < 3, net B (plane n q c) = Q q c) (hA : net B (ones (3 ^ n)) = Qall)
include hn hB hQ hA
theorem xb_bit {j : ℕ} (hreg : regOK Q Qall n j = true) (L : ℕ) {i : ℕ} (hi : i < 3 ^ n)
    (hj : cnt i n = j) : (getBlk n j (net B L)).testBit (loc B n j i) = L.testBit i := by
  obtain ⟨h1, h2⟩ := loc_lt hn hB hQ hA hreg hi hj
  rw [testBit_getBlk]
  simp only [h2, decide_true, Bool.true_and]
  rw [show off n j + loc B n j i = beta B i by simp only [loc]; omega, testBit_net_beta hn hB hQ hA]
theorem remBlk_spec (gt : ℕ → List (List (List ℕ))) {j : ℕ} (hok : BlockOK Q Qall n j)
    (hg : ∀ G ∈ gt (mOf j), ∀ T ∈ G, ∀ s ∈ T, 1 ≤ s) (L : ℕ) {i : ℕ} (hi : i < 3 ^ n)
    (hj : cnt i n = j) :
    (remBlk gt n j (net B L)).testBit (beta B i) = true ↔
      L.testBit i = true ∧ ∀ G ∈ gt (mOf j), ∃ i', RW n j G i i' ∧ L.testBit i' = false := by
  obtain ⟨h1, h2⟩ := loc_lt hn hB hQ hA hok.1 hi hj
  have hx := xb_bit hn hB hQ hA hok.1 L hi hj
  unfold remBlk
  by_cases h0 : getBlk n j (net B L) = 0
  · have : Nat.beq (getBlk n j (net B L)) 0 = true := by rw [h0]; rfl
    simp only [this, Nat.zero_testBit, Bool.false_eq_true, false_iff, not_and]
    rw [h0, Nat.zero_testBit] at hx
    intro h; rw [h] at hx; exact absurd hx (by simp)
  · have : Nat.beq (getBlk n j (net B L)) 0 = false := by
      rw [Bool.eq_false_iff, Ne, Nat.beq_eq]; exact h0
    simp only [this]
    change ((diff _ _) <<< off n j).testBit _ = true ↔ _
    rw [Nat.testBit_shiftLeft, testBit_diff]
    simp only [ge_iff_le, h1, decide_true, Bool.true_and]
    change ((getBlk n j (net B L)).testBit (loc B n j i) &&
      !(stay n j _ _).testBit (loc B n j i)) = true ↔ _
    rw [hx, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, testBit_stay]
    apply and_congr_right; intro _
    rw [not_exists]
    apply forall_congr'; intro G
    rw [not_and]
    apply imp_congr_right; intro hG
    rw [sat_spec hn hB hQ hA hok G (hg G hG) hi hj]
    simp only [not_forall, Bool.not_eq_true]
    apply exists_congr; intro i'
    constructor
    · rintro ⟨hr, hb⟩
      refine ⟨hr, ?_⟩
      rw [xb_bit hn hB hQ hA hok.1 L (RW_lt G hi hr) ((cnt_RW G hr).trans hj)] at hb
      exact hb
    · rintro ⟨hr, hb⟩
      refine ⟨hr, ?_⟩
      rw [xb_bit hn hB hQ hA hok.1 L (RW_lt G hi hr) ((cnt_RW G hr).trans hj)]
      exact hb
omit hn hB hQ hA in
theorem remBlk_region (gt : ℕ → List (List (List ℕ))) (j X p : ℕ)
    (h : (remBlk gt n j X).testBit p = true) : off n j ≤ p ∧ p < off n j + bsize n j := by
  unfold remBlk at h
  simp only at h
  cases hb : Nat.beq (getBlk n j X) 0
  · rw [hb] at h
    change ((diff _ _) <<< off n j).testBit _ = true at h
    rw [Nat.testBit_shiftLeft, testBit_diff, testBit_getBlk] at h
    simp only [ge_iff_le, Bool.and_eq_true, decide_eq_true_eq] at h
    omega
  · rw [hb] at h; simp at h
theorem remAll_spec (gt : ℕ → List (List (List ℕ))) (hok : ∀ j, 1 ≤ j → j ≤ n → BlockOK Q Qall n j)
    (X : ℕ) {i : ℕ} (hi : i < 3 ^ n) : ∀ J, J ≤ n →
    ((remAll gt n X J).testBit (beta B i) = true ↔
      1 ≤ cnt i n ∧ cnt i n ≤ J ∧ (remBlk gt n (cnt i n) X).testBit (beta B i) = true)
  | 0, _ => by simp [remAll]; omega
  | J + 1, hJ => by
    simp only [remAll]
    change ((remAll gt n X J) ||| (remBlk gt n (J + 1) X)).testBit _ = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, remAll_spec gt hok X hi J (by omega)]
    constructor
    · rintro (⟨h1, h2, h3⟩ | h)
      · exact ⟨h1, by omega, h3⟩
      · have := remBlk_region gt (J + 1) X _ h
        have hc := (beta_region hn hB hQ hA (hok (J + 1) (by omega) hJ).1 i hi).mp this
        exact ⟨by omega, by omega, hc ▸ h⟩
    · rintro ⟨h1, h2, h3⟩
      by_cases h : cnt i n ≤ J
      · exact Or.inl ⟨h1, h, h3⟩
      · right; rwa [show cnt i n = J + 1 by omega] at h3
def KOne (gt : ℕ → List (List (List ℕ))) (n : ℕ) (Λ : ℕ → Prop) : Prop :=
  ∀ i, Λ i → 1 ≤ cnt i n → ∃ G ∈ gt (mOf (cnt i n)), ∀ i', RW n (cnt i n) G i i' → Λ i'
def RClosed (n : ℕ) (Λ : ℕ → Prop) : Prop :=
  ∀ i, Λ i → ∀ π : ℕ → ℕ, (∀ c < 3, π c < 3) → (∀ c < 3, ∀ c' < 3, π c = π c' → c = c') →
    Λ (rl n π i)
theorem round_sound (gt : ℕ → List (List (List ℕ))) (hok : ∀ j, 1 ≤ j → j ≤ n → BlockOK Q Qall n j)
    (hcl : closOK n = true) (hg : ∀ m, ∀ G ∈ gt m, ∀ T ∈ G, ∀ s ∈ T, 1 ≤ s)
    {Λ : ℕ → Prop} (hlt : ∀ i, Λ i → i < 3 ^ n) (hK : KOne gt n Λ) (hR : RClosed n Λ) {L : ℕ}
    (hL : ∀ i, Λ i → L.testBit i = true) : ∀ i, Λ i → (round gt n B L).testBit i = true := by
  intro i hi
  unfold round
  rw [testBit_diff, hL i hi, Bool.true_and, Bool.not_eq_true']
  by_contra hc
  simp only [Bool.not_eq_false] at hc
  obtain ⟨π, hπ1, hπ2, hπ⟩ := clos_spec hn hcl _ (hlt i hi) hc
  set i'' := rl n π i
  have hi'' : Λ i'' := hR i hi π hπ1 hπ2
  have hlt'' := hlt i'' hi''
  rw [testBit_net _ (netWF_reverse B hB), remAll_spec hn hB hQ hA gt hok _ hlt'' n le_rfl] at hπ
  obtain ⟨h1, -, h3⟩ := hπ
  rw [remBlk_spec hn hB hQ hA gt (hok _ h1 (cnt_le _ _)) (hg _) L hlt'' rfl] at h3
  obtain ⟨G, hG, hall⟩ := hK i'' hi'' h1
  obtain ⟨i', hr, hb⟩ := h3.2 G hG
  rw [hL i' (hall i' hr)] at hb
  exact absurd hb (by simp)
end layout
end FCT.Bulk
end

-- FCT.Bulk.Words
section
namespace FCT.Bulk
theorem swapc_eq_zero {c : ℕ} : swapc c = 0 ↔ c = 0 := by
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ 3 ≤ c by omega) with rfl | rfl | rfl | h
  · decide
  · decide
  · decide
  · unfold swapc
    split <;> omega
theorem cnt_congr {i i' : ℕ} : ∀ r, (∀ q < r, (digit i q = 0 ↔ digit i' q = 0)) → cnt i r = cnt i' r
  | 0, _ => rfl
  | r + 1, h => by
    simp only [cnt]
    rw [cnt_congr r (fun q hq => h q (by omega))]
    have := h r (by omega)
    by_cases h0 : digit i r = 0
    · rw [if_pos h0, if_pos (this.mp h0)]
    · rw [if_neg h0, if_neg (fun h' => h0 (this.mpr h'))]
theorem cnt_gW_le {n j : ℕ} : ∀ (T : List ℕ) (i r : ℕ), r ≤ n → cnt (gW n j T i) r = cnt i r
  | [], _, _, _ => rfl
  | _ :: T, i, r, hr => by
    simp only [gW]; rw [cnt_togB r hr, cnt_gW_le T i r hr]
theorem digit_gW {n j q : ℕ} (hq : q < n) : ∀ (T : List ℕ) (i : ℕ),
    digit (gW n j T i) q = if cnt i n = j ∧ digit i q ≠ 0 ∧ T.count (cnt i q + 1) % 2 = 1
      then swapc (digit i q) else digit i q
  | [], i => by simp [gW]
  | s :: T, i => by
    simp only [gW]
    rw [digit_togB hq, cnt_gW_le T i n le_rfl, cnt_gW_le T i q (by omega), digit_gW hq T i,
      List.count_cons]
    have hd := digit_lt i q
    generalize digit i q = d at *
    generalize T.count (cnt i q + 1) = a
    generalize cnt i q = c
    have ha := Nat.mod_two_eq_zero_or_one a
    have hb : (a + 1) % 2 = 1 - a % 2 := by omega
    by_cases hj : cnt i n = j <;> by_cases e : s = c + 1 <;>
      rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl <;>
      rcases ha with ha | ha <;> simp_all [swapc] <;> omega
theorem count_tglK (m : ℕ) (ks : List ℕ) (K s : ℕ) :
    (tglK m ks K).count s % 2 = 1 ↔
      1 ≤ s ∧ s ≤ 2 * m ∧ (ks.getD (s - 1) 0 == K) ≠ (ks.getD (s % (2 * m)) 0 == K) := by
  have hnd : (tglK m ks K).Nodup := by
    unfold tglK
    apply List.Nodup.filterMap _ List.nodup_range
    intro a a' b ha ha'
    split_ifs at ha ha' <;> simp_all <;> omega
  have hmem : s ∈ tglK m ks K ↔
      1 ≤ s ∧ s ≤ 2 * m ∧ (ks.getD (s - 1) 0 == K) ≠ (ks.getD (s % (2 * m)) 0 == K) := by
    unfold tglK
    simp only [List.mem_filterMap, List.mem_range]
    constructor
    · rintro ⟨r, hr, h⟩
      split_ifs at h with hc
      · simp only [Option.some.injEq] at h
        subst h
        refine ⟨by omega, by omega, ?_⟩
        simp only [Nat.add_sub_cancel]
        simpa using hc
    · rintro ⟨h1, h2, h3⟩
      refine ⟨s - 1, by omega, ?_⟩
      rw [show s - 1 + 1 = s by omega, if_pos]
      simpa using h3
  rw [← hmem]
  constructor
  · intro h
    by_contra hn
    rw [List.count_eq_zero_of_not_mem hn] at h
    simp at h
  · intro h
    rw [List.count_eq_one_of_mem hnd h]
def MinNC (l : List ℕ) : Prop :=
  (∀ J < l.length, l.getD J 0 ≤ J ∧ l.getD (l.getD J 0) 0 = l.getD J 0) ∧
  ∀ a b c d, a < b → b < c → c < d → d < l.length →
    l.getD a 0 = l.getD c 0 → l.getD b 0 = l.getD d 0 → l.getD a 0 = l.getD b 0
theorem getD_concat_lt {l : List ℕ} {x J : ℕ} (h : J < l.length) : (l ++ [x]).getD J 0 = l.getD J 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem getD_concat_len {l : List ℕ} {x : ℕ} : (l ++ [x]).getD l.length 0 = x := by
  simp [List.getD_eq_getElem?_getD]
theorem mem_ncAux : ∀ (t : ℕ) (l : List ℕ), l.length = t → MinNC l → l ∈ ncAux t
  | 0, l, hl, _ => by rw [List.length_eq_zero_iff.mp hl]; simp [ncAux]
  | t + 1, l, hl, hM => by
    have hne : l ≠ [] := by intro h; rw [h] at hl; simp at hl
    set l' := l.dropLast with hl'
    set x := l.getLast hne with hx
    have hcat : l = l' ++ [x] := (List.dropLast_append_getLast hne).symm
    have hlen' : l'.length = t := by simp [l', hl]
    have gl : ∀ J < t, l.getD J 0 = l'.getD J 0 := by
      intro J hJ; rw [hcat, getD_concat_lt (by omega)]
    have gx : l.getD t 0 = x := by rw [hcat, ← hlen', getD_concat_len]
    have hM' : MinNC l' := by
      refine ⟨fun J hJ => ?_, fun a b c d hab hbc hcd hd h1 h2 => ?_⟩
      · rw [hlen'] at hJ
        obtain ⟨h1, h2⟩ := hM.1 J (by omega)
        rw [gl J hJ] at h1 h2
        rw [gl _ (by omega)] at h2
        exact ⟨h1, h2⟩
      · rw [hlen'] at hd
        have := hM.2 a b c d hab hbc hcd (by omega)
        rw [gl a (by omega), gl b (by omega), gl c (by omega), gl d (by omega)] at this
        exact this h1 h2
    have ih := mem_ncAux t l' hlen' hM'
    obtain ⟨hxle, hxx⟩ := hM.1 t (by omega)
    rw [gx] at hxle hxx
    rw [hcat]
    simp only [ncAux, List.mem_flatMap, List.mem_filterMap, List.mem_range]
    refine ⟨l', ih, x, by omega, ?_⟩
    rw [if_pos]
    unfold okExt
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not]
    refine ⟨?_, ?_⟩
    · rcases Nat.lt_or_ge x t with h | h
      · right; refine ⟨by omega, ?_⟩
        rw [← gl x h]
        rcases Nat.lt_or_ge x t with _ | _
        · have : l.getD x 0 = x := by
            have e := hxx
            rw [gl x h] at e
            rw [gl x h]; exact e
          exact this
        · omega
      · left; omega
    · intro j1 hj1 j2 hj2 j3 hj3
      by_contra hc
      simp only [not_or, not_not, Bool.not_eq_false, beq_iff_eq] at hc
      obtain ⟨⟨⟨⟨h12, h23⟩, h13⟩, h2x⟩, hne12⟩ := hc
      rw [hlen'] at hj1 hj2 hj3
      have := hM.2 j1 j2 j3 t h12 h23 hj3 (by omega)
      rw [gl j1 hj1, gl j2 hj2, gl j3 hj3, gx] at this
      have := this h13 h2x
      rw [this] at hne12; simp at hne12
end FCT.Bulk
end

-- FCT.Bulk.Link
section
namespace FCT.Bulk
open FCT.Dred
def dI (v : List ℕ) (n : ℕ) : ℕ := fromDigits (fun q => (Dred.get v (q + 1) ^^^ Dred.get v q) - 1) n
theorem xor_lt4 {x y : ℕ} (hx : x < 4) (hy : y < 4) : x ^^^ y < 4 := by
  have H : ∀ a b : Fin 4, a.val ^^^ b.val < 4 := by decide
  exact H ⟨x, hx⟩ ⟨y, hy⟩
theorem typ_step : ∀ x, x < 4 → ∀ y, y < 4 → ∀ z, z < 4 → x ^^^ y ≠ 0 →
    (((x ^^^ z = 0 ∨ x ^^^ z = 1) ↔ (y ^^^ z = 0 ∨ y ^^^ z = 1)) ↔ x ^^^ y = 1) := by
  have H : ∀ x y z : Fin 4, x.val ^^^ y.val ≠ 0 →
      (((x.val ^^^ z.val = 0 ∨ x.val ^^^ z.val = 1) ↔ (y.val ^^^ z.val = 0 ∨ y.val ^^^ z.val = 1)) ↔
        x.val ^^^ y.val = 1) := by decide
  intro x hx y hy z hz h
  exact H ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ h
section ring
variable {v : List ℕ} {n : ℕ} (hk : v.length = n + 1) (hv : ∀ d ∈ v, d < 4)
  (hp : ∀ p, 1 ≤ p → p ≤ n → get v p ^^^ get v (p - 1) ≠ 0)
  (hp0 : get v 0 ^^^ get v n ≠ 0)
include hv in
theorem get_lt4 (t : ℕ) : Dred.get v t < 4 := by
  unfold Dred.get; rw [List.getD_eq_getElem?_getD]
  cases h' : v[t]? with
  | none => simp
  | some d => simp only [Option.getD_some]; exact hv d (List.mem_of_getElem? h')
include hv hp in
theorem digit_dI {q : ℕ} (hq : q < n) : digit (dI v n) q = (get v (q + 1) ^^^ get v q) - 1 := by
  unfold dI
  have hf : ∀ q', ((fun q => (get v (q + 1) ^^^ get v q) - 1) q') < 3 := by
    intro q'
    have := xor_lt4 (get_lt4 hv (q' + 1)) (get_lt4 hv q')
    show (get v (q' + 1) ^^^ get v q') - 1 < 3
    omega
  exact digit_fromDigits _ hf n q hq
include hv hp in
theorem digit_dI_zero {q : ℕ} (hq : q < n) : digit (dI v n) q = 0 ↔ get v (q + 1) ^^^ get v q = 1 := by
  rw [digit_dI hv hp hq]
  have h0 := hp (q + 1) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at h0
  omega
include hv hp in
theorem dI_lt : dI v n < 3 ^ n := by
  unfold dI
  exact fromDigits_lt _ (fun q' => by
    have := xor_lt4 (get_lt4 hv (q' + 1)) (get_lt4 hv q'); omega) n
include hv hp in
theorem typ_cnt : ∀ p, p ≤ n → typ v 1 p = decide (cnt (dI v n) p % 2 = 0)
  | 0, _ => by simp [typ, cnt]
  | p + 1, hpn => by
    have ih := typ_cnt p (by omega)
    have hs := typ_step _ (get_lt4 hv (p + 1)) _ (get_lt4 hv p) _ (get_lt4 hv 0)
      (by have := hp (p + 1) (by omega) hpn; simpa using this)
    have hz := digit_dI_zero hv hp (show p < n by omega)
    have hc : cnt (dI v n) (p + 1) = cnt (dI v n) p + (if digit (dI v n) p = 0 then 0 else 1) := rfl
    unfold typ at ih ⊢
    rw [Bool.eq_iff_iff] at ih ⊢
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at ih ⊢
    rw [hc]
    by_cases h1 : Dred.get v (p + 1) ^^^ Dred.get v p = 1
    · rw [if_pos (hz.mpr h1)]; simp only [add_zero]; rw [← ih]; exact hs.mpr h1
    · rw [if_neg (fun h => h1 (hz.mp h))]
      have e := fun h => h1 (hs.mp h)
      omega
include hv hp hp0 in
theorem e0_iff : get v 0 ^^^ get v n = 1 ↔ cnt (dI v n) n % 2 = 0 := by
  have hs := typ_step _ (get_lt4 hv 0) _ (get_lt4 hv n) _ (get_lt4 hv 0) hp0
  have ht := typ_cnt hv hp n le_rfl
  unfold typ at ht
  rw [← hs]
  simp only [Nat.xor_self, true_or, true_iff]
  rw [Bool.eq_iff_iff] at ht
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at ht
  exact ht
end ring
def rho (i n p : ℕ) : ℕ := cnt i p % (2 * mOf (cnt i n))
theorem cnt_ivt (i : ℕ) : ∀ t r, r ≤ cnt i t → ∃ p, p ≤ t ∧ cnt i p = r
  | 0, r, h => ⟨0, le_rfl, by simp [cnt] at h ⊢; omega⟩
  | t + 1, r, h => by
    by_cases h' : r ≤ cnt i t
    · obtain ⟨p, hp, e⟩ := cnt_ivt i t r h'
      exact ⟨p, by omega, e⟩
    · refine ⟨t + 1, le_rfl, ?_⟩
      simp only [cnt] at h ⊢; split_ifs at h ⊢ <;> omega
theorem lt_of_cnt_lt {i p p' : ℕ} (h : cnt i p < cnt i p') : p < p' := by
  by_contra h'
  have := cnt_mono i (show p' ≤ p by omega)
  omega
open Classical in
noncomputable def rpos (i n r : ℕ) : ℕ := if h : ∃ p, p ≤ n ∧ cnt i p = r then Nat.find h else 0
theorem rpos_spec {i n r : ℕ} (hr : r ≤ cnt i n) : rpos i n r ≤ n ∧ cnt i (rpos i n r) = r := by
  classical
  have h := cnt_ivt i n r hr
  unfold rpos; rw [dif_pos h]
  exact Nat.find_spec h
theorem rpos_lt {i n r r' : ℕ} (h : r < r') (hr' : r' ≤ cnt i n) : rpos i n r < rpos i n r' := by
  apply lt_of_cnt_lt
  rw [(rpos_spec (by omega)).2, (rpos_spec hr').2]; exact h
theorem mod_cases {a b M : ℕ} (ha : a ≤ M) (hb : b ≤ M) (h : a % M = b % M) :
    a = b ∨ (a = 0 ∧ b = M) ∨ (a = M ∧ b = 0) := by
  rcases Nat.lt_or_ge a M with ha' | ha' <;> rcases Nat.lt_or_ge b M with hb' | hb'
  · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h; omega
  · have : b = M := by omega
    subst this; rw [Nat.mod_eq_of_lt ha', Nat.mod_self] at h; omega
  · have : a = M := by omega
    subst this; rw [Nat.mod_eq_of_lt hb', Nat.mod_self] at h; omega
  · omega
theorem any_congr' {α : Type} {p q : α → Bool} : ∀ (l : List α), (∀ x ∈ l, p x = q x) → l.any p = l.any q
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.any_cons]
    rw [h a (by simp), any_congr' l (fun x hx => h x (by simp [hx]))]
theorem svalB_congr (l : List ℕ) {g g' L : ℕ} (hgg : g ≤ g')
    (h : ∀ J0 J, J0 < l.length → J < l.length → g < J0 → J0 ≤ g' → ¬(g < J ∧ J ≤ g') →
      l.getD J0 0 = L → l.getD J 0 = L → False) : svalB l g L = svalB l g' L := by
  unfold svalB
  by_cases hin : ∃ J0, J0 < l.length ∧ g < J0 ∧ J0 ≤ g' ∧ l.getD J0 0 = L
  · obtain ⟨J0, h0, h1, h2, h3⟩ := hin
    have hall : ∀ J, J < l.length → l.getD J 0 = L → g < J ∧ J ≤ g' := by
      intro J hJ e; by_contra hc; exact h J0 J h0 hJ h1 h2 hc h3 e
    have e1 : (List.range l.length).any (fun J => decide (J ≤ g) && l.getD J 0 == L) = false := by
      rw [List.any_eq_false]; intro J hJ; rw [List.mem_range] at hJ
      intro hc; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      have := hall J hJ hc.2; omega
    have e2 : (List.range l.length).any (fun J => decide (g' < J) && l.getD J 0 == L) = false := by
      rw [List.any_eq_false]; intro J hJ; rw [List.mem_range] at hJ
      intro hc; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      have := hall J hJ hc.2; omega
    rw [e1, e2]; simp
  · have hiff : ∀ J ∈ List.range l.length, l.getD J 0 = L → (J ≤ g ↔ J ≤ g') := by
      intro J hJ e; rw [List.mem_range] at hJ
      constructor
      · intro; omega
      · intro hJg; by_contra hc; exact hin ⟨J, hJ, by omega, hJg, e⟩
    have p1 : ∀ J ∈ List.range l.length,
        (decide (J ≤ g) && l.getD J 0 == L) = (decide (J ≤ g') && l.getD J 0 == L) := by
      intro J hJ
      by_cases e : l.getD J 0 = L
      · have := hiff J hJ e; simp only [e, beq_self_eq_true, Bool.and_true]
        exact decide_eq_decide.mpr this
      · have : (l.getD J 0 == L) = false := by simpa using e
        rw [this]; simp
    have p2 : ∀ J ∈ List.range l.length,
        (decide (g < J) && l.getD J 0 == L) = (decide (g' < J) && l.getD J 0 == L) := by
      intro J hJ
      by_cases e : l.getD J 0 = L
      · have := hiff J hJ e; simp only [e, beq_self_eq_true, Bool.and_true]
        exact decide_eq_decide.mpr (by omega)
      · have : (l.getD J 0 == L) = false := by simpa using e
        rw [this]; simp
    rw [any_congr' _ p1, any_congr' _ p2, List.filter_congr p1]
theorem sigC_congr (l : List ℕ) {g g' : ℕ} (h : ∀ L, svalB l g L = svalB l g' L) :
    sigC l g = sigC l g' := by
  unfold sigC
  congr 1
  funext L acc
  rw [h L]
def Brun (B : ℕ → ℕ → Prop) (i n : ℕ) : ℕ → ℕ → Prop :=
  fun J J' => B (rpos i n (2 * J)) (rpos i n (2 * J'))
theorem brun_equiv {B : ℕ → ℕ → Prop} (hB : Equivalence B) (i n : ℕ) : Equivalence (Brun B i n) :=
  ⟨fun _ => hB.refl _, hB.symm, hB.trans⟩
noncomputable def lamL (B : ℕ → ℕ → Prop) (hB : Equivalence B) (i n : ℕ) : List ℕ :=
  (List.range (mOf (cnt i n))).map (canon (Brun B i n) (brun_equiv hB i n))
theorem lamL_getD {B : ℕ → ℕ → Prop} (hB : Equivalence B) {i n J : ℕ} (hJ : J < mOf (cnt i n)) :
    (lamL B hB i n).getD J 0 = canon (Brun B i n) (brun_equiv hB i n) J :=
  get_map_range _ hJ
theorem lamL_length {B : ℕ → ℕ → Prop} (hB : Equivalence B) (i n : ℕ) :
    (lamL B hB i n).length = mOf (cnt i n) := by simp [lamL]
section vec
variable {v : List ℕ} {n : ℕ} (hk : v.length = n + 1) (hv : ∀ d ∈ v, d < 4)
  (hp : ∀ p, 1 ≤ p → p ≤ n → Dred.get v p ^^^ Dred.get v (p - 1) ≠ 0)
  (hp0 : Dred.get v 0 ^^^ Dred.get v n ≠ 0) {B : ℕ → ℕ → Prop} (hA : Adm v 1 B)
include hk hv hp hA in
theorem rel_same_cnt {p : ℕ} : ∀ p', p ≤ p' → p' ≤ n → cnt (dI v n) p = cnt (dI v n) p' → B p p'
  | 0, h1, _, _ => by rw [Nat.le_zero.mp h1]; exact hA.equiv.refl _
  | t + 1, h1, h2, h3 => by
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · rw [e]; exact hA.equiv.refl _
    · have m1 := cnt_mono (dI v n) (show p ≤ t by omega)
      have m2 : cnt (dI v n) (t + 1) = cnt (dI v n) t + (if digit (dI v n) t = 0 then 0 else 1) := rfl
      have hz : digit (dI v n) t = 0 := by
        by_contra hc; rw [if_neg hc] at m2; omega
      have hx := (digit_dI_zero hv hp (show t < n by omega)).mp hz
      have hB := hA.edge t (by omega) hx
      exact hA.equiv.trans (rel_same_cnt t (by omega) (by omega) (by rw [m2, if_pos hz] at h3; omega))
        (hA.equiv.symm hB)
theorem two_mOf (j : ℕ) : 2 * mOf j = j ∨ (2 * mOf j = j + 1 ∧ j % 2 = 1) := by
  unfold mOf; omega
include hk hv hp hp0 hA in
theorem rel_same_rho {p p' : ℕ} (hpn : p ≤ n) (hp'n : p' ≤ n)
    (h : rho (dI v n) n p = rho (dI v n) n p') : B p p' := by
  have c1 := cnt_mono (dI v n) hpn
  have c2 := cnt_mono (dI v n) hp'n
  have hM := two_mOf (cnt (dI v n) n)
  unfold rho at h
  have same : ∀ a b, a ≤ n → b ≤ n → cnt (dI v n) a = cnt (dI v n) b → B a b := by
    intro a b ha hb e
    rcases le_total a b with hab | hab
    · exact rel_same_cnt hk hv hp hA b hab hb e
    · exact hA.equiv.symm (rel_same_cnt hk hv hp hA a hab ha e.symm)
  have wrap : ∀ a b, a ≤ n → b ≤ n → cnt (dI v n) a = 0 → cnt (dI v n) b = 2 * mOf (cnt (dI v n) n) →
      B a b := by
    intro a b ha hb ea eb
    have := cnt_mono (dI v n) hb
    have hjn : cnt (dI v n) n = 2 * mOf (cnt (dI v n) n) := by omega
    have hev : cnt (dI v n) n % 2 = 0 := by omega
    have he0 := (e0_iff hv hp hp0).mpr hev
    have hw := hA.wrap (by omega) (by rw [hk, Nat.add_sub_cancel]; exact he0)
    rw [hk, Nat.add_sub_cancel] at hw
    have h0 : B a 0 := same a 0 ha (Nat.zero_le _) (by rw [ea]; rfl)
    have hn : B n b := same n b le_rfl hb (by omega)
    exact hA.equiv.trans h0 (hA.equiv.trans hw hn)
  rcases mod_cases (by omega) (by omega) h with e | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact same p p' hpn hp'n e
  · exact wrap p p' hpn hp'n e1 e2
  · exact hA.equiv.symm (wrap p' p hp'n hpn e2 e1)
include hk hA in
theorem minNC_lamL : MinNC (lamL B hA.equiv (dI v n) n) := by
  set i := dI v n
  have hM := two_mOf (cnt i n)
  have hjn := cnt_mono i (le_refl n)
  refine ⟨fun J hJ => ?_, fun a b c d hab hbc hcd hd h1 h2 => ?_⟩
  · rw [lamL_length] at hJ
    rw [lamL_getD _ hJ]
    have hle := canon_le (Brun B i n) (brun_equiv hA.equiv i n) J
    refine ⟨hle, ?_⟩
    rw [lamL_getD _ (by omega), canon_canon]
  · rw [lamL_length] at hd
    rw [lamL_getD _ (by omega), lamL_getD _ (by omega)] at h1 h2 ⊢
    have r1 := rel_of_canon_eq _ _ h1
    have r2 := rel_of_canon_eq _ _ h2
    apply canon_eq_of
    have hdj : 2 * d ≤ cnt i n := by omega
    have := hA.noncross _ _ _ _ (rpos_lt (by omega) (by omega)) (rpos_lt (by omega) (by omega))
      (rpos_lt (by omega) hdj) (by rw [hk]; have := (rpos_spec hdj).1; omega) r1 r2
    exact this
include hk hv hp hp0 hA in
theorem key_rel {p p' : ℕ} (hpn : p ≤ n) (hp'n : p' ≤ n) (h : B p p') (hj : 1 ≤ cnt (dI v n) n) :
    clsKey (lamL B hA.equiv (dI v n) n) (rho (dI v n) n p) =
      clsKey (lamL B hA.equiv (dI v n) n) (rho (dI v n) n p') := by
  set i := dI v n with hi
  set j := cnt i n with hjdef
  set M := 2 * mOf j with hMdef
  have hM := two_mOf j
  have hMpos : 0 < M := by omega
  have c1 := cnt_mono i hpn
  have c2 := cnt_mono i hp'n
  have ty := typ_eq hA hv (by norm_num) (show p < v.length by omega) (show p' < v.length by omega) h
  rw [typ_cnt hv hp p hpn, typ_cnt hv hp p' hp'n] at ty
  have par : cnt i p % 2 = cnt i p' % 2 := by
    by_cases e : cnt i p % 2 = 0
    · have : decide (cnt i p' % 2 = 0) = true := by rw [← ty]; simpa using e
      simp at this; omega
    · have : decide (cnt i p' % 2 = 0) = false := by rw [← ty]; simpa using e
      simp at this; omega
  have rpar : ∀ x, rho i n x % 2 = cnt i x % 2 := by
    intro x; unfold rho
    exact Nat.mod_mod_of_dvd _ (by rw [← hMdef]; exact ⟨mOf j, rfl⟩)
  have rlt : ∀ x, rho i n x < M := fun x => Nat.mod_lt _ hMpos
  have hlen := lamL_length hA.equiv i n
  rw [← hjdef] at hlen
  unfold clsKey
  by_cases ev : cnt i p % 2 = 0
  · have e1 : rho i n p % 2 = 0 := by rw [rpar]; exact ev
    have e2 : rho i n p' % 2 = 0 := by rw [rpar]; omega
    rw [if_pos e1, if_pos e2]
    set r := rho i n p
    set r' := rho i n p'
    have hr := rlt p
    have hr' := rlt p'
    rw [lamL_getD _ (show r / 2 < mOf j by omega), lamL_getD _ (show r' / 2 < mOf j by omega)]
    apply canon_eq_of
    unfold Brun
    rw [show 2 * (r / 2) = r by omega, show 2 * (r' / 2) = r' by omega]
    have tor : ∀ x y, x ≤ n → rho i n x = y → y < M → B (rpos i n y) x := by
      intro x y hx e hy
      have hy' : y ≤ j := by
        have : y ≤ cnt i x := by rw [← e]; exact Nat.mod_le _ _
        omega
      obtain ⟨s1, s2⟩ := rpos_spec hy'
      apply rel_same_rho hk hv hp hp0 hA s1 hx
      rw [e]; unfold rho; rw [s2, ← hjdef, ← hMdef, Nat.mod_eq_of_lt hy]
    exact hA.equiv.trans (tor p r hpn rfl hr) (hA.equiv.trans h (hA.equiv.symm (tor p' r' hp'n rfl hr')))
  · have e1 : ¬ rho i n p % 2 = 0 := by rw [rpar]; exact ev
    have e2 : ¬ rho i n p' % 2 = 0 := by rw [rpar]; omega
    rw [if_neg e1, if_neg e2]
    congr 1
    have rodd : ∀ x, x ≤ n → cnt i x % 2 = 1 → rho i n x = cnt i x := by
      intro x hx hodd
      unfold rho
      have := cnt_mono i hx
      apply Nat.mod_eq_of_lt
      rw [← hjdef]; omega
    rw [rodd p hpn (by omega), rodd p' hp'n (by omega)]
    have side : ∀ x y, x ≤ n → y ≤ n → B x y → cnt i x % 2 = 1 → cnt i y % 2 = 1 →
        cnt i x ≤ cnt i y → sigC (lamL B hA.equiv i n) (cnt i x / 2) =
          sigC (lamL B hA.equiv i n) (cnt i y / 2) := by
      intro x y hx hy hxy ox oy hle
      have cx := cnt_mono i hx
      have cy := cnt_mono i hy
      rcases Nat.eq_or_lt_of_le hle with e | hlt
      · rw [e]
      apply sigC_congr
      intro L
      apply svalB_congr _ (by omega)
      intro J0 J hJ0 hJ h1 h2 h3 e0 e
      rw [hlen] at hJ0 hJ
      rw [lamL_getD _ hJ0] at e0
      rw [lamL_getD _ hJ] at e
      have hrel : B (rpos i n (2 * J0)) (rpos i n (2 * J)) :=
        rel_of_canon_eq (Brun B i n) (brun_equiv hA.equiv i n) (e0.trans e.symm)
      have hJ0j : 2 * J0 ≤ j := by omega
      have hJj : 2 * J ≤ j := by omega
      obtain ⟨a1, a2⟩ := rpos_spec hJ0j
      obtain ⟨b1, b2⟩ := rpos_spec hJj
      have xr0 : x < rpos i n (2 * J0) := lt_of_cnt_lt (by rw [a2]; omega)
      have r0y : rpos i n (2 * J0) < y := lt_of_cnt_lt (by rw [a2]; omega)
      have tx : typ v 1 x = false := by rw [typ_cnt hv hp x hx]; simp; omega
      have t0 : typ v 1 (rpos i n (2 * J0)) = true := by rw [typ_cnt hv hp _ a1, a2]; simp
      have t1 : typ v 1 (rpos i n (2 * J)) = true := by rw [typ_cnt hv hp _ b1, b2]; simp
      rcases Nat.lt_or_ge (cnt i x / 2) J with _ | _
      all_goals first
        | (have hJg : J ≤ cnt i x / 2 := by omega
           have r1x : rpos i n (2 * J) < x := lt_of_cnt_lt (by rw [b2]; omega)
           have := hA.noncross _ _ _ _ r1x xr0 r0y (by omega) (hA.equiv.symm hrel) hxy
           have := typ_eq hA hv (by norm_num) (show rpos i n (2 * J) < v.length by omega)
             (show x < v.length by omega) this
           rw [t1, tx] at this; exact absurd this (by simp))
        | (have hJg : cnt i y / 2 < J := by omega
           have yr1 : y < rpos i n (2 * J) := lt_of_cnt_lt (by rw [b2]; omega)
           have := hA.noncross _ _ _ _ xr0 r0y yr1 (by omega) hxy hrel
           have := typ_eq hA hv (by norm_num) (show x < v.length by omega)
             (show rpos i n (2 * J0) < v.length by omega) this
           rw [tx, t0] at this; exact absurd this (by simp))
    rcases le_total (cnt i p) (cnt i p') with hle | hle
    · exact side p p' hpn hp'n h (by omega) (by omega) hle
    · exact (side p' p hp'n hpn (hA.equiv.symm h) (by omega) (by omega) hle).symm
theorem flip_fin : ∀ x y : Fin 4, ∀ a b : Bool, x.val ^^^ y.val ≠ 0 → (x.val ^^^ y.val = 1 → a = b) →
    ((if a then x.val ^^^ 1 else x.val) ^^^ (if b then y.val ^^^ 1 else y.val)) - 1 =
      if (x.val ^^^ y.val) - 1 ≠ 0 ∧ a ≠ b then swapc ((x.val ^^^ y.val) - 1) else (x.val ^^^ y.val) - 1 := by
  decide
include hv in
theorem get_flipL_lt4 (S : ℕ → Bool) (t : ℕ) : Dred.get (flipL v 1 S) t < 4 := by
  by_cases ht : t < v.length
  · rw [get_flipL ht]
    split_ifs
    · exact xor_lt4 (get_lt4 hv t) (by norm_num)
    · exact get_lt4 hv t
  · unfold Dred.get
    rw [List.getD_eq_default _ _ (by rw [flipL_length]; omega)]; norm_num
theorem digit_dI' {w : List ℕ} (hg : ∀ t, Dred.get w t < 4) {q : ℕ} (hq : q < n) :
    digit (dI w n) q = (Dred.get w (q + 1) ^^^ Dred.get w q) - 1 := by
  unfold dI
  exact digit_fromDigits _ (fun q' => by have := xor_lt4 (hg (q' + 1)) (hg q'); omega) n q hq
theorem dI_lt' {w : List ℕ} (hg : ∀ t, Dred.get w t < 4) : dI w n < 3 ^ n := by
  unfold dI
  exact fromDigits_lt _ (fun q' => by have := xor_lt4 (hg (q' + 1)) (hg q'); omega) n
include hk hv hp in
theorem flip_digit (S : ℕ → Bool)
    (hS : ∀ q < n, Dred.get v (q + 1) ^^^ Dred.get v q = 1 → S (q + 1) = S q) {q : ℕ} (hq : q < n) :
    digit (dI (flipL v 1 S) n) q = if digit (dI v n) q ≠ 0 ∧ S (q + 1) ≠ S q
      then swapc (digit (dI v n) q) else digit (dI v n) q := by
  rw [digit_dI' (get_flipL_lt4 hv S) hq, digit_dI hv hp hq, get_flipL (by omega), get_flipL (by omega)]
  have h0 := hp (q + 1) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at h0
  exact flip_fin ⟨_, get_lt4 hv (q + 1)⟩ ⟨_, get_lt4 hv q⟩ (S (q + 1)) (S q) h0 (hS q hq)
include hk hv hp in
theorem cnt_flip (S : ℕ → Bool)
    (hS : ∀ q < n, Dred.get v (q + 1) ^^^ Dred.get v q = 1 → S (q + 1) = S q) {r : ℕ} (hr : r ≤ n) :
    cnt (dI (flipL v 1 S) n) r = cnt (dI v n) r := by
  apply cnt_congr r
  intro q hq
  rw [flip_digit hk hv hp S hS (by omega)]
  split_ifs
  · exact swapc_eq_zero
  · exact Iff.rfl
theorem tog_core {d : ℕ} (hd : d < 3) (a b c e : Bool) (Q P : Prop) [Decidable Q] [Decidable P]
    (hQ : Q) (hP : d ≠ 0 → (P ↔ e ≠ c)) :
    (if Q ∧ (if d ≠ 0 ∧ a ≠ b then swapc d else d) ≠ 0 ∧ P
      then swapc (if d ≠ 0 ∧ a ≠ b then swapc d else d) else (if d ≠ 0 ∧ a ≠ b then swapc d else d)) =
    (if d ≠ 0 ∧ (a ^^ c) ≠ (b ^^ e) then swapc d else d) := by
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl
  · simp
  · have := hP (by decide)
    by_cases hp : P <;> cases a <;> cases b <;> cases c <;> cases e <;> simp_all [swapc]
  · have := hP (by decide)
    by_cases hp : P <;> cases a <;> cases b <;> cases c <;> cases e <;> simp_all [swapc]
include hk hv hp in
theorem tog_flip (hj : 1 ≤ cnt (dI v n) n) (ks : List ℕ) (K : ℕ) (S0 : ℕ → Bool)
    (hS0 : ∀ q < n, Dred.get v (q + 1) ^^^ Dred.get v q = 1 → S0 (q + 1) = S0 q) :
    gW n (cnt (dI v n) n) (tglK (mOf (cnt (dI v n) n)) ks K) (dI (flipL v 1 S0) n) =
      dI (flipL v 1 (fun p => S0 p ^^ (ks.getD (rho (dI v n) n p) 0 == K))) n := by
  set i := dI v n with hi
  set j := cnt i n with hjdef
  have hM := two_mOf j
  set R : ℕ → Bool := fun p => (ks.getD (rho i n p) 0 == K) with hR
  have hS' : ∀ q < n, Dred.get v (q + 1) ^^^ Dred.get v q = 1 →
      (S0 (q + 1) ^^ R (q + 1)) = (S0 q ^^ R q) := by
    intro q hq hx
    have hz := (digit_dI_zero hv hp hq).mpr hx
    have : cnt i (q + 1) = cnt i q := by
      show cnt i q + (if digit i q = 0 then 0 else 1) = cnt i q; rw [if_pos hz]; rfl
    simp only [hR, rho, this, hS0 q hq hx]
  apply eq_of_digits n _ _ (gW_lt _ (dI_lt' (get_flipL_lt4 hv S0))) (dI_lt' (get_flipL_lt4 hv _))
  intro q hq
  rw [digit_gW hq, cnt_flip hk hv hp S0 hS0 le_rfl, cnt_flip hk hv hp S0 hS0 (by omega : q ≤ n),
    flip_digit hk hv hp S0 hS0 hq, flip_digit hk hv hp _ hS' hq]
  have hd := digit_lt i q
  apply tog_core hd _ _ _ _ _ _ hjdef.symm
  intro hz
  rw [count_tglK]
  have hc1 : cnt i (q + 1) = cnt i q + 1 := by
    show cnt i q + (if digit i q = 0 then 0 else 1) = _; rw [if_neg hz]
  have hcn := cnt_mono i (show q + 1 ≤ n by omega)
  have hM2 : 0 < 2 * mOf j := by omega
  have rq : rho i n q = cnt i q := by
    unfold rho; rw [← hjdef]; exact Nat.mod_eq_of_lt (by omega)
  have rq1 : rho i n (q + 1) = (cnt i q + 1) % (2 * mOf j) := by
    unfold rho; rw [← hjdef, hc1]
  have hle : cnt i q + 1 ≤ 2 * mOf j := by omega
  show _ ↔ (ks.getD (rho i n q) 0 == K) ≠ (ks.getD (rho i n (q + 1)) 0 == K)
  rw [rq, rq1, Nat.add_sub_cancel]
  constructor
  · exact fun h => h.2.2
  · exact fun h => ⟨Nat.le_add_left 1 _, hle, h⟩
end vec
def RingVec (n : ℕ) (v : List ℕ) : Prop :=
  v.length = n + 1 ∧ (∀ d ∈ v, d < 4) ∧
  (∀ p, 1 ≤ p → p ≤ n → Dred.get v p ^^^ Dred.get v (p - 1) ≠ 0) ∧ Dred.get v 0 ^^^ Dred.get v n ≠ 0
def wordsOf (n : ℕ) (Λ : List ℕ → Prop) : ℕ → Prop := fun i => ∃ v, Λ v ∧ dI v n = i
def IsUnion (v : List ℕ) (B : ℕ → ℕ → Prop) (S : ℕ → Bool) : Prop := ∀ a b, a < v.length → b < v.length → B a b → S a = S b
theorem IsUnion.xor {v : List ℕ} {B : ℕ → ℕ → Prop} {S R : ℕ → Bool} (hS : IsUnion v B S) (hR : IsUnion v B R) :
    IsUnion v B fun p => S p ^^ R p := fun a b ha hb hab => congrArg₂ Bool.xor (hS a b ha hb hab) (hR a b ha hb hab)
def Flips (n : ℕ) (v : List ℕ) (B : ℕ → ℕ → Prop) (T : List ℕ) : Prop :=
  ∃ R, IsUnion v B R ∧ ∀ S, IsUnion v B S → gW n (cnt (dI v n) n) T (dI (flipL v 1 S) n) = dI (flipL v 1 fun p => S p ^^ R p) n
theorem gens_flip {n : ℕ} {v : List ℕ} (hr : RingVec n v) {B : ℕ → ℕ → Prop} (hA : Adm v 1 B) :
    ∃ l ∈ ncAux (mOf (cnt (dI v n) n)), ∀ T ∈ gensOf (mOf (cnt (dI v n) n)) l, Flips n v B T := by
  obtain ⟨hk, hv, hp, hp0⟩ := hr
  set i := dI v n with hi
  set j := cnt i n with hjdef
  set l := lamL B hA.equiv i n with hl
  set ks := runKeys (mOf j) l with hks
  have hM := two_mOf j
  refine ⟨l, mem_ncAux _ l (lamL_length hA.equiv i n) (minNC_lamL hk hA), fun T hT => ?_⟩
  have hj : 1 ≤ j := by
    by_contra h
    have h0 : mOf j = 0 := by unfold mOf; omega
    have : l = [] := List.eq_nil_of_length_eq_zero ((lamL_length hA.equiv i n).trans h0)
    rw [h0, this] at hT
    exact absurd hT (by decide +revert)
  unfold gensOf at hT
  have := List.mem_of_mem_dropLast hT
  simp only [List.mem_map] at this
  obtain ⟨K, _, rfl⟩ := this
  refine ⟨fun p => ks.getD (rho i n p) 0 == K, fun a b ha hb hab => ?_, fun S hS =>
    tog_flip hk hv hp hj ks K S fun q hq hx => hS _ _ (by omega) (by omega) (hA.edge q (by omega) hx)⟩
  have hM2 : 0 < 2 * mOf j := by omega
  have g1 : ks.getD (rho i n a) 0 = clsKey l (rho i n a) := get_map_range _ (Nat.mod_lt _ hM2)
  have g2 : ks.getD (rho i n b) 0 = clsKey l (rho i n b) := get_map_range _ (Nat.mod_lt _ hM2)
  show (ks.getD (rho i n a) 0 == K) = (ks.getD (rho i n b) 0 == K)
  rw [g1, g2]
  exact congrArg (· == K) (key_rel hk hv hp hp0 hA (show a ≤ n by omega) (show b ≤ n by omega) hab hj)
theorem dI_flip_lt {n : ℕ} {v : List ℕ} (hr : RingVec n v) (S : ℕ → Bool) : dI (flipL v 1 S) n < 3 ^ n := dI_lt' (get_flipL_lt4 hr.2.1 S)
theorem dI_flip_none {n : ℕ} {v : List ℕ} (hr : RingVec n v) : dI (flipL v 1 fun _ => false) n = dI v n := by
  apply eq_of_digits n _ _ (dI_flip_lt hr _) (dI_lt' (get_lt4 hr.2.1))
  intro q hq
  rw [flip_digit hr.1 hr.2.1 hr.2.2.1 _ (fun _ _ _ => rfl) hq]; simp
end FCT.Bulk
namespace FCT.Bulk
def PermClosed (Λ : List ℕ → Prop) : Prop :=
  ∀ v, Λ v → ∀ σ : ℕ → ℕ, (∀ x < 4, σ x < 4) → (∀ x < 4, ∀ y < 4, σ x = σ y → x = y) → Λ (v.map σ)
theorem xor_aut : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → ∀ x y : Fin 4, x ≠ y →
    ((if x.val = 0 then 0 else (if x.val = 1 then a.val else if x.val = 2 then b.val else c.val) + 1) ^^^
      (if y.val = 0 then 0 else (if y.val = 1 then a.val else if y.val = 2 then b.val else c.val) + 1)) - 1 =
    (if (x.val ^^^ y.val) - 1 = 0 then a.val else if (x.val ^^^ y.val) - 1 = 1 then b.val else c.val) := by
  decide
theorem rl_perm {n : ℕ} {π : ℕ → ℕ} (hπ : ∀ c < 3, π c < 3) (hinj : ∀ c < 3, ∀ c' < 3, π c = π c' → c = c') :
    ∃ A : ℕ → ℕ, (∀ x < 4, A x < 4) ∧ (∀ x < 4, ∀ y < 4, A x = A y → x = y) ∧ ∀ v, RingVec n v → dI (v.map A) n = rl n π (dI v n) := by
  set A : ℕ → ℕ := fun x => if x = 0 then 0 else π (x - 1) + 1 with hAdef
  have hA4 : ∀ x < 4, A x < 4 := by
    intro x hx; simp only [hAdef]; split_ifs
    · omega
    · have := hπ (x - 1) (by omega); omega
  have hAi : ∀ x < 4, ∀ y < 4, A x = A y → x = y := by
    intro x hx y hy e
    simp only [hAdef] at e
    split_ifs at e with h1 h2 h2 <;>
      first | omega | (have := hinj (x - 1) (by omega) (y - 1) (by omega) (by omega); omega)
  refine ⟨A, hA4, hAi, fun v ⟨hk, hv, hp, hp0⟩ => ?_⟩
  have hgm : ∀ t, t < n + 1 → Dred.get (v.map A) t = A (Dred.get v t) := by
    intro t ht
    unfold Dred.get
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by omega),
      List.getElem_map]
  have hg' : ∀ t, Dred.get (v.map A) t < 4 := by
    intro t
    by_cases ht : t < n + 1
    · rw [hgm t ht]; exact hA4 _ (get_lt4 hv t)
    · unfold Dred.get; rw [List.getD_eq_default _ _ (by simp; omega)]; norm_num
  apply eq_of_digits n _ _ (dI_lt' hg') (fromDigits_lt _ (fun q => hπ _ (digit_lt _ q)) n)
  intro q hq
  rw [digit_dI' hg' hq, hgm _ (by omega), hgm _ (by omega),
    digit_fromDigits _ (fun q => hπ _ (digit_lt _ q)) n q hq, digit_dI hv hp hq]
  have h0 := hp (q + 1) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at h0
  have x4 := get_lt4 hv (q + 1)
  have y4 := get_lt4 hv q
  have hne : Dred.get v (q + 1) ≠ Dred.get v q := by
    intro e; rw [e, Nat.xor_self] at h0; exact h0 rfl
  have p0 := hπ 0 (by norm_num)
  have p1 := hπ 1 (by norm_num)
  have p2 := hπ 2 (by norm_num)
  have key := xor_aut ⟨π 0, p0⟩ ⟨π 1, p1⟩ ⟨π 2, p2⟩
    (fun h => by have := hinj 0 (by norm_num) 1 (by norm_num) (congrArg Fin.val h); omega)
    (fun h => by have := hinj 0 (by norm_num) 2 (by norm_num) (congrArg Fin.val h); omega)
    (fun h => by have := hinj 1 (by norm_num) 2 (by norm_num) (congrArg Fin.val h); omega)
    ⟨_, x4⟩ ⟨_, y4⟩ (fun h => hne (congrArg Fin.val h))
  simp only at key
  have hAx : ∀ x < 4, A x = (if x = 0 then 0 else
      (if x = 1 then π 0 else if x = 2 then π 1 else π 2) + 1) := by
    intro x hx
    simp only [hAdef]
    rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
  have hπk : ∀ k < 3, π k = (if k = 0 then π 0 else if k = 1 then π 1 else π 2) := by
    intro k hk
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> rfl
  rw [hAx _ x4, hAx _ y4, key, ← hπk _ (by have := xor_lt4 x4 y4; omega)]
theorem rclosed_of_perm {n : ℕ} {Λ : List ℕ → Prop} (hΛ : ∀ v, Λ v → RingVec n v)
    (hP : PermClosed Λ) : RClosed n (wordsOf n Λ) := by
  rintro _ ⟨v, hv, rfl⟩ π hπ hinj
  obtain ⟨A, h1, h2, h3⟩ := rl_perm (n := n) hπ hinj
  exact ⟨_, hP v hv A h1 h2, h3 v (hΛ v hv)⟩
end FCT.Bulk
end

-- FCT.DredX
section
namespace FCT.Dred
def Conf.Good (C : Conf) (v : List ℕ) : Prop :=
  ∃ col : List ℕ, col.length = C.nF ∧ (∀ d ∈ col, d < 4) ∧
    (∀ i, i < v.length → get col i = get v i) ∧ C.PairsOK col
theorem enc_lt4 : ∀ v : List ℕ, (∀ d ∈ v, d < 4) → enc v < 4 ^ v.length
  | [], _ => by simp [enc]
  | d :: l, h => by
    have hd : d < 4 := h d (by simp)
    have := enc_lt4 l (fun x hx => h x (by simp [hx]))
    simp only [enc, List.length_cons, pow_succ]
    omega
end FCT.Dred
end

-- FCT.Counted
section
namespace FCT.Dred
open Finset
noncomputable def unions (k : ℕ) (B : ℕ → ℕ → Prop) : Finset (Fin k → Bool) := by
  classical exact univ.filter fun S => ∀ i j : Fin k, B i j → S i = S j
theorem mem_unions {k : ℕ} {B : ℕ → ℕ → Prop} {S : Fin k → Bool} : S ∈ unions k B ↔ ∀ i j : Fin k, B i j → S i = S j := by
  simp [unions]
def ext {k : ℕ} (S : Fin k → Bool) (i : ℕ) : Bool := if h : i < k then S ⟨i, h⟩ else false
theorem ext_lt {k : ℕ} (S : Fin k → Bool) {i : ℕ} (h : i < k) : ext S i = S ⟨i, h⟩ := dif_pos h
noncomputable def switchSum (k : ℕ) (v : List ℕ) (B : ℕ → ℕ → Prop) (y : List ℕ → ℤ) : ℤ := ∑ S ∈ unions k B, y (flipL v 1 (ext S))
def Counted (k : ℕ) (Λ : List ℕ → Prop) : Prop :=
  ∃ W : Multiset (List ℕ), (∀ v, v ∈ W ↔ Λ v) ∧
    (∀ σ : ℕ → ℕ, (∀ x < 4, σ x < 4) → (∀ x < 4, ∀ y < 4, σ x = σ y → x = y) → W.map (List.map σ) = W) ∧
    ∀ y : List ℕ → ℤ, (∀ v, Λ v → ∀ B, Adm v 1 B →
      (∀ S : ℕ → Bool, (∀ i j, i < v.length → j < v.length → B i j → S i = S j) → Λ (flipL v 1 S)) → 0 ≤ switchSum k v B y) →
      0 ≤ (W.map y).sum
theorem average {α β : Type*} {K : Finset α} {I : α → Finset β} {act : α → β → α} (h1 : ∀ a ∈ K, ∀ b ∈ I a, act a b ∈ K)
    (h2 : ∀ a ∈ K, ∀ b ∈ I a, I (act a b) = I a) (h3 : ∀ a ∈ K, ∀ b ∈ I a, act (act a b) b = a) (h4 : ∀ a ∈ K, (I a).Nonempty)
    {y : α → ℤ} (hy : ∀ a ∈ K, 0 ≤ ∑ b ∈ I a, y (act a b)) : 0 ≤ ∑ a ∈ K, y a := by
  have key : (∑ a ∈ K, (y a : ℚ)) = ∑ a ∈ K, (∑ b ∈ I a, (y (act a b) : ℚ)) / #(I a) := by
    have e1 : ∀ a ∈ K, (y a : ℚ) = ∑ _b ∈ I a, (y a : ℚ) / #(I a) := by
      intro a ha
      have : (#(I a) : ℚ) ≠ 0 := by exact_mod_cast (card_pos.2 (h4 a ha)).ne'
      rw [sum_const, nsmul_eq_mul, mul_div_assoc', mul_div_cancel_left₀ _ this]
    rw [sum_congr rfl e1, sum_sigma', sum_congr rfl fun a _ => sum_div .., sum_sigma']
    refine sum_nbij' (fun x => ⟨act x.1 x.2, x.2⟩) (fun x => ⟨act x.1 x.2, x.2⟩) ?_ ?_ ?_ ?_ ?_
    all_goals
      rintro ⟨a, b⟩ h
      rw [mem_sigma] at h
      obtain ⟨ha, hb⟩ := h
    · exact mem_sigma.2 ⟨h1 a ha b hb, by rw [h2 a ha b hb]; exact hb⟩
    · exact mem_sigma.2 ⟨h1 a ha b hb, by rw [h2 a ha b hb]; exact hb⟩
    · simp [h3 a ha b hb]
    · simp [h3 a ha b hb]
    · simp only [h3 a ha b hb, h2 a ha b hb]
  have : (0 : ℚ) ≤ ∑ a ∈ K, (y a : ℚ) := by
    rw [key]
    exact sum_nonneg fun a ha => div_nonneg (by exact_mod_cast hy a ha) (Nat.cast_nonneg _)
  exact_mod_cast this
structure RingSet (k : ℕ) (Λ : List ℕ → Prop) : Prop where
  kempe : KClosed Λ
  perm : FCT.Bulk.PermClosed Λ
  proper : ∀ v, Λ v → v.length = k ∧ (∀ d ∈ v, d < 4) ∧ properV k v = true
  counted : Counted k Λ
def DRedX (C : Conf) : Prop := ∀ Λ : List ℕ → Prop, RingSet C.k Λ → (∀ v, Λ v → ¬ C.Good v) → ∀ v, ¬ Λ v
theorem dredX_of_dred (C : Conf) (hkF : C.k ≤ C.nF) (h : DRed C) : DRedX C := by
  obtain ⟨b0, hinit, hD⟩ := h
  intro Λ hR hng
  apply hD Λ hR.kempe (fun v hv => ⟨(hR.proper v hv).1, (hR.proper v hv).2.1⟩)
  intro v hv
  obtain ⟨h1, h4, hpr⟩ := hR.proper v hv
  have hx : enc v < 4 ^ C.k := h1 ▸ enc_lt4 v h4
  simp only [initChunk, List.all_eq_true, List.mem_range, Nat.zero_add] at hinit
  have := hinit _ hx
  rw [← h1, dec_enc _ h4, h1] at this
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at this
  rcases this with (h | h) | h
  · rw [hpr] at h; exact absurd h (by simp)
  · exact h
  · exact absurd (C.goodV_sound h h4 (by rw [h1]; exact hkF)) (hng v hv)
end FCT.Dred
end

-- FCT.NodeTrace
section
namespace FCT
open Equiv Function FCT.Dred
universe u
namespace Map
variable {E : Type u} [DecidableEq E] [Finite E] (O : Map E) (r0 : E) (k : ℕ)
theorem fin4_xor_val (a b : Fin 4) : (a ^^^ b).val = a.val ^^^ b.val := by
  revert a b; decide
theorem get_vec {k : ℕ} (g : ℕ → Fin 4) {i : ℕ} (hi : i < k) :
    Dred.get ((List.range k).map (fun i => (g i).val)) i = (g i).val := get_map_range _ hi
def nodeVec (κ : E → Fin 4) : List ℕ := (List.range k).map (fun i => (κ (O.rd r0 i)).val)
def nodeSet : List ℕ → Prop := fun v => ∃ κ, O.Coloring κ ∧ v = O.nodeVec r0 k κ
variable {O r0 k}
theorem nodeVec_length (κ : E → Fin 4) : (O.nodeVec r0 k κ).length = k := by simp [nodeVec]
theorem get_nodeVec (κ : E → Fin 4) {i : ℕ} (hi : i < k) :
    Dred.get (O.nodeVec r0 k κ) i = (κ (O.rd r0 i)).val := get_vec _ hi
theorem rd_mod' (hper : minimalPeriod O.n r0 = k) (i : ℕ) : O.rd r0 i = O.rd r0 (i % k) := by
  unfold rd; rw [← hper, iterate_mod_minimalPeriod_eq]
theorem nodeVec_adm (hPO : O.Planar) (hpO : O.Plain) (hk : 0 < k) (hper : minimalPeriod O.n r0 = k) {κ : E → Fin 4}
    (hκ : O.Coloring κ) (c : Fin 4) : Adm (O.nodeVec r0 k κ) c.val (O.RingLink κ c r0) := by
  have rd_mod := rd_mod' hper
  have gv : ∀ i, i < k → Dred.get (O.nodeVec r0 k κ) i = (κ (O.rd r0 i)).val :=
    fun i hi => get_nodeVec _ hi
  have hlv : (O.nodeVec r0 k κ).length = k := nodeVec_length _
  refine ⟨ringLink_equiv _ _ _ _, ?_, ?_, ?_, ?_⟩
  · intro i hi h
    rw [hlv] at hi
    apply ringLink_edge O hκ c r0 i
    apply Fin.ext
    rw [fin4_xor_val, ← gv _ hi, ← gv _ (by omega)]; exact h
  · intro hk0 h
    rw [hlv] at h ⊢
    have := ringLink_edge O hκ c r0 (k - 1) (by
      apply Fin.ext
      rw [fin4_xor_val, show k - 1 + 1 = k by omega, rd_mod k, Nat.mod_self,
        ← gv 0 hk, ← gv _ (by omega)]
      exact h)
    rw [show k - 1 + 1 = k by omega] at this
    unfold RingLink at this ⊢
    rwa [rd_mod k, Nat.mod_self] at this
  · intro i j hi hj h
    rw [hlv] at hi hj
    rw [gv i hi, gv j hj, ← fin4_xor_val]
    rcases ringLink_class O hκ c r0 h with h' | h'
    · left; rw [h']; rfl
    · right; rw [h']
  · intro i j l m h1 h2 h3 hm hil hjm
    rw [hlv] at hm
    exact ringLink_noncross O hPO hpO κ c r0 h1 h2 h3 (by rw [hper]; exact hm) hil hjm
theorem nodeVec_switch (hk : 0 < k) (hper : minimalPeriod O.n r0 = k) (κ : E → Fin 4) (c : Fin 4) {S : ℕ → Bool}
    (hS : ∀ i j, i < k → j < k → O.RingLink κ c r0 i j → S i = S j) :
    O.nodeVec r0 k (O.ringSwitch κ c r0 fun i => S (i % k) = true) = flipL (O.nodeVec r0 k κ) c.val S := by
  have rd_mod := rd_mod' hper
  have hS' : ∀ i j, O.RingLink κ c r0 i j → (S (i % k) = true ↔ S (j % k) = true) := by
    intro i j h
    have : O.RingLink κ c r0 (i % k) (j % k) := by
      unfold RingLink at h ⊢; rwa [← rd_mod, ← rd_mod]
    rw [hS _ _ (Nat.mod_lt _ hk) (Nat.mod_lt _ hk) this]
  unfold flipL
  rw [nodeVec_length]
  apply List.map_congr_left
  intro i hi
  have hi := List.mem_range.1 hi
  rw [ringSwitch_rd O κ c r0 hS' i, get_nodeVec _ hi, Nat.mod_eq_of_lt hi]
  split_ifs <;> simp [fin4_xor_val]
theorem nodeSet_kclosed (hPO : O.Planar) (hpO : O.Plain) (hk : 0 < k)
    (hper : minimalPeriod O.n r0 = k) : KClosed (O.nodeSet r0 k) := by
  rintro v ⟨κ, hκ, rfl⟩ c hc1 hc3
  refine ⟨_, nodeVec_adm hPO hpO hk hper hκ ⟨c, by omega⟩, fun S hS => ?_⟩
  rw [nodeVec_length] at hS
  exact ⟨_, O.ringSwitch_coloring hpO hκ _ r0 _, (nodeVec_switch hk hper κ _ hS).symm⟩
theorem nodeSet_perm : FCT.Bulk.PermClosed (O.nodeSet r0 k) := by
  rintro v ⟨κ, hκ, rfl⟩ σ hσ hinj
  let κ' : E → Fin 4 := fun z => ⟨σ (κ z).val, hσ _ (κ z).isLt⟩
  refine ⟨κ', fun x => ⟨?_, ?_⟩, ?_⟩
  · simp only [κ', (hκ x).1]
  · intro e
    apply (hκ x).2
    apply Fin.ext
    exact hinj _ (κ _).isLt _ (κ _).isLt (congrArg Fin.val e)
  · simp [nodeVec, κ']
theorem nodeSet_proper (hk : 0 < k) (hper : minimalPeriod O.n r0 = k) :
    ∀ v, O.nodeSet r0 k v → v.length = k ∧ (∀ d ∈ v, d < 4) ∧ properV k v = true := by
  have rd_mod := rd_mod' hper
  rintro v ⟨κ, hκ, rfl⟩
  refine ⟨nodeVec_length _, ?_, ?_⟩
  · intro d hd
    simp only [nodeVec, List.mem_map] at hd
    obtain ⟨i, -, rfl⟩ := hd
    exact (κ _).isLt
  · by_contra h
    simp only [Bool.not_eq_true] at h
    simp only [properV, List.all_eq_false, List.mem_range, bne_iff_ne, ne_eq,
      not_not] at h
    obtain ⟨i, hi, he⟩ := h
    have hi' : (i + k - 1) % k < k := Nat.mod_lt _ hk
    rw [get_nodeVec _ hi, get_nodeVec _ hi'] at he
    have hprev : O.rd r0 ((i + k - 1) % k) = O.n.symm (O.rd r0 i) := by
      apply O.n.injective
      rw [Equiv.apply_symm_apply, show O.n (O.rd r0 ((i + k - 1) % k)) =
        O.rd r0 ((i + k - 1) % k + 1) from (iterate_succ_apply' _ _ _).symm,
        rd_mod ((i + k - 1) % k + 1), rd_mod i]
      congr 1
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i + k - 1 + 1 = i + k by omega,
        Nat.add_mod_right]
    rw [hprev, ← f_e_eq, (hκ _).1] at he
    exact (hκ _).2 (Fin.ext he.symm)
open Finset in
theorem nodeSet_counted (hPO : O.Planar) (hpO : O.Plain) (hk : 0 < k) (hper : minimalPeriod O.n r0 = k) : Counted k (O.nodeSet r0 k) := by
  classical
  have := Fintype.ofFinite E
  let K : Finset (E → Fin 4) := univ.filter O.Coloring
  have mK : ∀ κ, κ ∈ K ↔ O.Coloring κ := fun κ => by simp [K]
  refine ⟨K.val.map (O.nodeVec r0 k), fun v => ?_, fun σ hσ hinj => ?_, fun y hy => ?_⟩
  · simp only [Multiset.mem_map, Finset.mem_val, mK, nodeSet, eq_comm]
  · let σ' : Fin 4 → Fin 4 := fun x => ⟨σ x.val, hσ _ x.isLt⟩
    have hσ' : Injective σ' := fun a b h => Fin.ext (hinj _ a.isLt _ b.isLt (congrArg Fin.val h))
    let f : (E → Fin 4) ↪ (E → Fin 4) := ⟨fun κ => σ' ∘ κ, hσ'.comp_left⟩
    have hf : K.map f = K := by
      apply Finset.eq_of_subset_of_card_le _ (by rw [card_map])
      intro κ' h
      obtain ⟨κ, hκ, rfl⟩ := Finset.mem_map.1 h
      exact (mK _).2 fun x => ⟨congrArg σ' (((mK κ).1 hκ) x).1, fun e => (((mK κ).1 hκ) x).2 (hσ' e)⟩
    have : List.map σ ∘ O.nodeVec r0 k = O.nodeVec r0 k ∘ f := by
      funext κ; simp [nodeVec, f, σ']
    conv_rhs => rw [← hf]
    rw [Finset.map_val, Multiset.map_map, Multiset.map_map, this]
  · rw [Multiset.map_map]
    let P (S : Fin k → Bool) : ℕ → Prop := fun i => ext S (i % k) = true
    have hP : ∀ κ, ∀ S ∈ unions k (O.RingLink κ 1 r0), ∀ i j, i < k → j < k → O.RingLink κ 1 r0 i j → ext S i = ext S j := by
      intro κ S hS i j hi hj h
      rw [ext_lt S hi, ext_lt S hj]; exact mem_unions.1 hS _ _ h
    refine average (I := fun κ => unions k (O.RingLink κ 1 r0)) (act := fun κ S => O.ringSwitch κ 1 r0 (P S)) (y := y ∘ O.nodeVec r0 k)
      (fun κ h S _ => (mK _).2 (O.ringSwitch_coloring hpO ((mK κ).1 h) 1 r0 _)) (fun κ h S _ => ?_)
      (fun κ h S _ => O.ringSwitch_twice ((mK κ).1 h) 1 r0 _) (fun κ _ => ⟨fun _ => false, mem_unions.2 fun _ _ _ => rfl⟩) fun κ h => ?_
    · have := O.ringSwitch_cdart ((mK κ).1 h) 1 r0 (P S)
      unfold RingLink; rw [this]
    · have h := (mK κ).1 h
      have := hy _ ⟨κ, h, rfl⟩ _ (nodeVec_adm hPO hpO hk hper h 1) fun S hS => by
        rw [nodeVec_length] at hS
        exact ⟨_, O.ringSwitch_coloring hpO h 1 r0 _, (nodeVec_switch hk hper κ 1 hS).symm⟩
      rw [switchSum] at this
      refine this.trans_eq (sum_congr rfl fun S hS => ?_)
      exact congrArg y (nodeVec_switch hk hper κ 1 (hP κ S hS)).symm
theorem nodeSet_ring (hPO : O.Planar) (hpO : O.Plain) (hk : 0 < k) (hper : minimalPeriod O.n r0 = k) : RingSet k (O.nodeSet r0 k) :=
  ⟨nodeSet_kclosed hPO hpO hk hper, nodeSet_perm, nodeSet_proper hk hper, nodeSet_counted hPO hpO hk hper⟩
end Map
end FCT
end

-- FCT.RingFacts
section
namespace FCT
open FCT.Dred
theorem get_reverse {v : List ℕ} {i : ℕ} (hi : i < v.length) :
    Dred.get v.reverse i = Dred.get v (v.length - 1 - i) := by
  simp only [Dred.get, List.getD_eq_getElem?_getD, List.getElem?_reverse hi]
theorem kclosed_reverse {Λ : List ℕ → Prop} (hK : KClosed Λ) : KClosed (fun v => Λ v.reverse) := by
  classical
  intro w hw c hc1 hc3
  set L := w.length
  obtain ⟨B, hB, hfl⟩ := hK _ hw c hc1 hc3
  have hlen : w.reverse.length = L := List.length_reverse
  have gw : ∀ i, i < L → Dred.get w i = Dred.get w.reverse (L - 1 - i) := by
    intro i hi
    rw [get_reverse (show L - 1 - i < w.length by omega)]
    congr 1; omega
  have grw : ∀ i, i < L → Dred.get w.reverse i = Dred.get w (L - 1 - i) := by
    intro i hi; rw [gw (L - 1 - i) (by omega)]; congr 1; omega
  let B' : ℕ → ℕ → Prop := fun i j => B (L - 1 - i) (L - 1 - j)
  refine ⟨B', ⟨⟨fun i => hB.equiv.refl _, fun h => hB.equiv.symm h,
    fun h1 h2 => hB.equiv.trans h1 h2⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i hi h
    have hi' : i + 1 < L := hi
    show B (L - 1 - (i + 1)) (L - 1 - i)
    have := hB.edge (L - 1 - (i + 1)) (by rw [hlen]; omega)
    rw [show L - 1 - (i + 1) + 1 = L - 1 - i by omega, grw _ (by omega), grw _ (by omega),
      show L - 1 - (L - 1 - i) = i by omega, show L - 1 - (L - 1 - (i + 1)) = i + 1 by omega,
      Nat.xor_comm] at this
    exact hB.equiv.symm (this h)
  · intro h0 h
    have h0' : 0 < L := h0
    show B (L - 1 - 0) (L - 1 - (L - 1))
    rw [Nat.sub_zero, show L - 1 - (L - 1) = 0 by omega]
    have := hB.wrap (by rw [hlen]; exact h0')
    rw [hlen, grw 0 h0', grw (L - 1) (by omega), Nat.sub_zero,
      show L - 1 - (L - 1) = 0 by omega, Nat.xor_comm] at this
    exact hB.equiv.symm (this h)
  · intro i j hi hj h
    have hi' : i < L := hi
    have hj' : j < L := hj
    have := hB.cls _ _ (by rw [hlen]; omega) (by rw [hlen]; omega) h
    rwa [← gw i hi', ← gw j hj'] at this
  · intro i j l m h1 h2 h3 hm hil hjm
    have hm' : m < L := hm
    have hn := hB.noncross (L - 1 - m) (L - 1 - l) (L - 1 - j) (L - 1 - i) (by omega) (by omega)
      (by omega) (by rw [hlen]; omega) (hB.equiv.symm hjm) (hB.equiv.symm hil)
    exact hB.equiv.trans (hB.equiv.trans hil (hB.equiv.symm hn)) (hB.equiv.symm hjm)
  · intro S hS
    let S' : ℕ → Bool := fun i => S (L - 1 - i)
    have hS' : ∀ i j, i < w.reverse.length → j < w.reverse.length → B i j → S' i = S' j := by
      intro i j hi hj h
      rw [hlen] at hi hj
      apply hS (L - 1 - i) (L - 1 - j) (by omega) (by omega)
      show B (L - 1 - (L - 1 - i)) (L - 1 - (L - 1 - j))
      rw [show L - 1 - (L - 1 - i) = i by omega, show L - 1 - (L - 1 - j) = j by omega]
      exact h
    have key := hfl S' hS'
    have e : flipL w.reverse c S' = (flipL w c S).reverse := by
      apply List.ext_getElem
      · simp [flipL]
      · intro i h1 h2
        have hi : i < L := by simpa [flipL] using h1
        have hiL : L - 1 - i < L := by omega
        simp only [List.getElem_reverse, flipL, List.getElem_map, List.getElem_range,
          List.length_map, List.length_range]
        simp only [S', grw i hi, show w.length - 1 - i = L - 1 - i from rfl]
    show Λ (flipL w c S).reverse
    rw [← e]; exact key
theorem permClosed_reverse {Λ : List ℕ → Prop} (hP : FCT.Bulk.PermClosed Λ) :
    FCT.Bulk.PermClosed (fun v => Λ v.reverse) := by
  intro v hv σ h1 h2
  have := hP _ hv σ h1 h2
  simpa [List.map_reverse] using this
def firstOcc : List ℕ → List ℕ → List ℕ
  | acc, [] => acc
  | acc, x :: v => firstOcc (if x ∈ acc then acc else acc ++ [x]) v
def relab (v : List ℕ) (x : ℕ) : ℕ := (firstOcc [] (v ++ [0, 1, 2, 3])).idxOf x
def canon4 : Bool → Bool → List ℕ
  | true, true => [0, 1, 0, 1]
  | true, false => [0, 1, 0, 2]
  | false, true => [0, 1, 2, 1]
  | false, false => [0, 1, 2, 3]
set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 100000 in
theorem relab4F : ∀ a b c d : Fin 4, a ≠ b → b ≠ c → c ≠ d → d ≠ a →
    (∀ x : Fin 4, relab [a, b, c, d] x < 4) ∧
    (∀ x y : Fin 4, relab [a, b, c, d] x = relab [a, b, c, d] y → x = y) ∧
    [a.val, b, c, d].map (relab [a, b, c, d]) = canon4 (decide (a = c)) (decide (b = d)) := by
  decide
set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 100000 in
theorem relab3F : ∀ a b c : Fin 4, a ≠ b → b ≠ c → c ≠ a →
    (∀ x : Fin 4, relab [a, b, c] x < 4) ∧
    (∀ x y : Fin 4, relab [a, b, c] x = relab [a, b, c] y → x = y) ∧
    [a.val, b, c].map (relab [a, b, c]) = [0, 1, 2] := by
  decide
theorem relab2F : ∀ a b : Fin 4, a ≠ b →
    (∀ x : Fin 4, relab [a, b] x < 4) ∧
    (∀ x y : Fin 4, relab [a, b] x = relab [a, b] y → x = y) ∧
    [a.val, b].map (relab [a, b]) = [0, 1] := by
  decide
theorem fin_ne {a b : ℕ} (ha : a < 4) (hb : b < 4) (h : a ≠ b) :
    (⟨a, ha⟩ : Fin 4) ≠ ⟨b, hb⟩ := fun e => h (congrArg Fin.val e)
theorem relab4 {a b c d : ℕ} (ha : a < 4) (hb : b < 4) (hc : c < 4) (hd : d < 4) (h1 : a ≠ b)
    (h2 : b ≠ c) (h3 : c ≠ d) (h4 : d ≠ a) :
    (∀ x < 4, relab [a, b, c, d] x < 4) ∧
    (∀ x < 4, ∀ y < 4, relab [a, b, c, d] x = relab [a, b, c, d] y → x = y) ∧
    [a, b, c, d].map (relab [a, b, c, d]) = canon4 (decide (a = c)) (decide (b = d)) := by
  obtain ⟨s1, s2, s3⟩ := relab4F ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ (fin_ne ha hb h1) (fin_ne hb hc h2)
    (fin_ne hc hd h3) (fin_ne hd ha h4)
  refine ⟨fun x hx => s1 ⟨x, hx⟩, fun x hx y hy e => congrArg Fin.val (s2 ⟨x, hx⟩ ⟨y, hy⟩ e), ?_⟩
  simpa [Fin.ext_iff] using s3
theorem relab3 {a b c : ℕ} (ha : a < 4) (hb : b < 4) (hc : c < 4) (h1 : a ≠ b)
    (h2 : b ≠ c) (h3 : c ≠ a) :
    (∀ x < 4, relab [a, b, c] x < 4) ∧
    (∀ x < 4, ∀ y < 4, relab [a, b, c] x = relab [a, b, c] y → x = y) ∧
    [a, b, c].map (relab [a, b, c]) = [0, 1, 2] := by
  obtain ⟨s1, s2, s3⟩ := relab3F ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ (fin_ne ha hb h1) (fin_ne hb hc h2)
    (fin_ne hc ha h3)
  exact ⟨fun x hx => s1 ⟨x, hx⟩, fun x hx y hy e => congrArg Fin.val (s2 ⟨x, hx⟩ ⟨y, hy⟩ e), s3⟩
theorem relab2 {a b : ℕ} (ha : a < 4) (hb : b < 4) (h1 : a ≠ b) :
    (∀ x < 4, relab [a, b] x < 4) ∧
    (∀ x < 4, ∀ y < 4, relab [a, b] x = relab [a, b] y → x = y) ∧
    [a, b].map (relab [a, b]) = [0, 1] := by
  obtain ⟨s1, s2, s3⟩ := relab2F ⟨a, ha⟩ ⟨b, hb⟩ (fin_ne ha hb h1)
  exact ⟨fun x hx => s1 ⟨x, hx⟩, fun x hx y hy e => congrArg Fin.val (s2 ⟨x, hx⟩ ⟨y, hy⟩ e), s3⟩
open FCT.Bulk in
theorem ne_of_xor {x y : ℕ} (h : x ^^^ y ≠ 0) : x ≠ y := by
  rintro rfl; exact h (Nat.xor_self x)
open FCT.Bulk in
theorem ringVec3_shape {v : List ℕ} (h : RingVec 3 v) : ∃ a b c d, v = [a, b, c, d] ∧ a < 4 ∧
    b < 4 ∧ c < 4 ∧ d < 4 ∧ a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ d ≠ a := by
  obtain ⟨hl, hd, hp, hw⟩ := h
  match v, hl with
  | [a, b, c, d], _ =>
    refine ⟨a, b, c, d, rfl, hd a (by simp), hd b (by simp), hd c (by simp), hd d (by simp), ?_, ?_, ?_, ?_⟩
    · exact (ne_of_xor (hp 1 le_rfl (by norm_num))).symm
    · exact (ne_of_xor (hp 2 (by norm_num) (by norm_num))).symm
    · exact (ne_of_xor (hp 3 (by norm_num) le_rfl)).symm
    · exact (ne_of_xor hw).symm
open FCT.Bulk in
theorem ringVec2_shape {v : List ℕ} (h : RingVec 2 v) : ∃ a b c, v = [a, b, c] ∧ a < 4 ∧
    b < 4 ∧ c < 4 ∧ a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  obtain ⟨hl, hd, hp, hw⟩ := h
  match v, hl with
  | [a, b, c], _ =>
    refine ⟨a, b, c, rfl, hd a (by simp), hd b (by simp), hd c (by simp), ?_, ?_, ?_⟩
    · exact (ne_of_xor (hp 1 le_rfl (by norm_num))).symm
    · exact (ne_of_xor (hp 2 (by norm_num) le_rfl)).symm
    · exact (ne_of_xor hw).symm
open FCT.Bulk in
theorem ringVec1_shape {v : List ℕ} (h : RingVec 1 v) : ∃ a b, v = [a, b] ∧ a < 4 ∧
    b < 4 ∧ a ≠ b := by
  obtain ⟨hl, hd, hp, hw⟩ := h
  match v, hl with
  | [a, b], _ =>
    exact ⟨a, b, rfl, hd a (by simp), hd b (by simp), (ne_of_xor (hp 1 le_rfl le_rfl)).symm⟩
open FCT.Bulk in
theorem meet2 {Λ1 Λ2 : List ℕ → Prop} (hP1 : PermClosed Λ1) (hP2 : PermClosed Λ2)
    (hR1 : ∀ v, Λ1 v → RingVec 1 v) (hR2 : ∀ v, Λ2 v → RingVec 1 v)
    (h1 : ∃ v, Λ1 v) (h2 : ∃ v, Λ2 v) : ∃ v, Λ1 v ∧ Λ2 v := by
  obtain ⟨v, hv⟩ := h1; obtain ⟨w, hw⟩ := h2
  obtain ⟨a, b, rfl, ha, hb, hab⟩ := ringVec1_shape (hR1 _ hv)
  obtain ⟨a', b', rfl, ha', hb', hab'⟩ := ringVec1_shape (hR2 _ hw)
  obtain ⟨s1, s2, s3⟩ := relab2 ha hb hab
  obtain ⟨t1, t2, t3⟩ := relab2 ha' hb' hab'
  have := hP1 _ hv _ s1 s2; have := hP2 _ hw _ t1 t2
  exact ⟨[0, 1], s3 ▸ ‹Λ1 _›, t3 ▸ ‹Λ2 _›⟩
open FCT.Bulk in
theorem meet3 {Λ1 Λ2 : List ℕ → Prop} (hP1 : PermClosed Λ1) (hP2 : PermClosed Λ2)
    (hR1 : ∀ v, Λ1 v → RingVec 2 v) (hR2 : ∀ v, Λ2 v → RingVec 2 v)
    (h1 : ∃ v, Λ1 v) (h2 : ∃ v, Λ2 v) : ∃ v, Λ1 v ∧ Λ2 v := by
  obtain ⟨v, hv⟩ := h1; obtain ⟨w, hw⟩ := h2
  obtain ⟨a, b, c, rfl, ha, hb, hc, h1, h2, h3⟩ := ringVec2_shape (hR1 _ hv)
  obtain ⟨a', b', c', rfl, ha', hb', hc', h1', h2', h3'⟩ := ringVec2_shape (hR2 _ hw)
  obtain ⟨s1, s2, s3⟩ := relab3 ha hb hc h1 h2 h3
  obtain ⟨t1, t2, t3⟩ := relab3 ha' hb' hc' h1' h2' h3'
  have := hP1 _ hv _ s1 s2; have := hP2 _ hw _ t1 t2
  exact ⟨[0, 1, 2], s3 ▸ ‹Λ1 _›, t3 ▸ ‹Λ2 _›⟩
open FCT.Bulk in
theorem canon4_mem {Λ : List ℕ → Prop} (hP : PermClosed Λ) (hR : ∀ v, Λ v → RingVec 3 v)
    {v : List ℕ} (hv : Λ v) :
    Λ (canon4 (decide (get v 0 = get v 2)) (decide (get v 1 = get v 3))) := by
  obtain ⟨a, b, c, d, rfl, ha, hb, hc, hd, h1, h2, h3, h4⟩ := ringVec3_shape (hR _ hv)
  obtain ⟨s1, s2, s3⟩ := relab4 ha hb hc hd h1 h2 h3 h4
  have := hP _ hv _ s1 s2
  rw [s3] at this
  simpa [Dred.get] using this
theorem kclosed_I3 {Λ : List ℕ → Prop} (hK : KClosed Λ) (h : Λ [0, 1, 2, 3]) :
    Λ [2, 1, 2, 3] ∨ Λ [0, 3, 2, 3] := by
  classical
  obtain ⟨B, hB, hfl⟩ := hK _ h 2 (by norm_num) (by norm_num)
  have cl : ∀ i j, i < 4 → j < 4 → B i j → get [0, 1, 2, 3] i ^^^ get [0, 1, 2, 3] j = 0 ∨
      get [0, 1, 2, 3] i ^^^ get [0, 1, 2, 3] j = 2 := fun i j hi hj => hB.cls i j hi hj
  have n13 : B 0 2 → ¬ B 1 3 := by
    intro h02 h13
    have := hB.noncross 0 1 2 3 (by norm_num) (by norm_num) (by norm_num) (by simp) h02 h13
    have := cl 0 1 (by norm_num) (by norm_num) this
    simp [Dred.get] at this
  by_cases h02 : B 0 2
  · right
    have := hfl (fun i => i == 1) (by
      intro i j hi hj hij
      simp only [List.length_cons, List.length_nil] at hi hj
      have hji := hB.equiv.symm hij
      interval_cases i <;> interval_cases j <;> simp_all [Dred.get] <;>
        first | exact absurd (cl _ _ (by norm_num) (by norm_num) hij) (by simp)
              | exact absurd hij (n13 h02)
              | exact absurd hji (n13 h02))
    rwa [show flipL [0, 1, 2, 3] 2 (fun i => i == 1) = [0, 3, 2, 3] by decide] at this
  · left
    have := hfl (fun i => i == 0) (by
      intro i j hi hj hij
      simp only [List.length_cons, List.length_nil] at hi hj
      have hji := hB.equiv.symm hij
      interval_cases i <;> interval_cases j <;> simp_all [Dred.get] <;>
        first | exact absurd (cl _ _ (by norm_num) (by norm_num) hij) (by simp)
              | exact absurd hij h02
              | exact absurd hji h02)
    rwa [show flipL [0, 1, 2, 3] 2 (fun i => i == 0) = [2, 1, 2, 3] by decide] at this
open FCT.Bulk in
theorem pat4 {Λ : List ℕ → Prop} (hK : KClosed Λ) (hP : PermClosed Λ)
    (hR : ∀ v, Λ v → RingVec 3 v) (ha : ∃ v, Λ v ∧ get v 0 ≠ get v 2)
    (hb : ∃ v, Λ v ∧ get v 1 ≠ get v 3) :
    (Λ [0, 1, 2, 3] ∧ (Λ [0, 1, 0, 2] ∨ Λ [0, 1, 2, 1])) ∨ (Λ [0, 1, 0, 2] ∧ Λ [0, 1, 2, 1]) := by
  have c3 : Λ [0, 1, 2, 3] → Λ [0, 1, 0, 2] ∨ Λ [0, 1, 2, 1] := by
    intro h
    rcases kclosed_I3 hK h with h' | h'
    · left; simpa [canon4, Dred.get] using canon4_mem hP hR h'
    · right; simpa [canon4, Dred.get] using canon4_mem hP hR h'
  obtain ⟨v, hv, hv02⟩ := ha
  obtain ⟨w, hw, hw13⟩ := hb
  have cv := canon4_mem hP hR hv
  have cw := canon4_mem hP hR hw
  rw [decide_eq_false hv02] at cv
  rw [decide_eq_false hw13] at cw
  by_cases hD : Λ [0, 1, 2, 3]
  · exact Or.inl ⟨hD, c3 hD⟩
  · cases h1 : decide (get v 1 = get v 3) <;> cases h2 : decide (get w 0 = get w 2) <;>
      simp only [h1, h2, canon4] at cv cw
    · exact absurd cv hD
    · exact absurd cv hD
    · exact absurd cw hD
    · exact Or.inr ⟨cw, cv⟩
open FCT.Bulk in
theorem meet4 {Λ1 Λ2 : List ℕ → Prop} (hK1 : KClosed Λ1) (hP1 : PermClosed Λ1)
    (hR1 : ∀ v, Λ1 v → RingVec 3 v) (hK2 : KClosed Λ2) (hP2 : PermClosed Λ2)
    (hR2 : ∀ v, Λ2 v → RingVec 3 v)
    (h1a : ∃ v, Λ1 v ∧ get v 0 ≠ get v 2) (h1b : ∃ v, Λ1 v ∧ get v 1 ≠ get v 3)
    (h2a : ∃ v, Λ2 v ∧ get v 0 ≠ get v 2) (h2b : ∃ v, Λ2 v ∧ get v 1 ≠ get v 3) :
    ∃ v, Λ1 v ∧ Λ2 v := by
  rcases pat4 hK1 hP1 hR1 h1a h1b with ⟨d1, e1 | e1⟩ | ⟨e1, f1⟩ <;>
  rcases pat4 hK2 hP2 hR2 h2a h2b with ⟨d2, e2 | e2⟩ | ⟨e2, f2⟩ <;>
  first | exact ⟨_, d1, d2⟩ | exact ⟨_, e1, e2⟩ | exact ⟨_, e1, f2⟩ | exact ⟨_, f1, e2⟩ | exact ⟨_, f1, f2⟩
end FCT
end

-- FCT.Perm.FirstReturn
section
namespace FCT
open Equiv Function
universe u
variable {α : Type u} [Finite α] (σ : Perm α) (P : α → Prop)
def IsFR (x y : α) : Prop :=
  ∃ j, 0 < j ∧ y = (⇑σ)^[j] x ∧ P y ∧ ∀ i, 0 < i → i < j → ¬ P ((⇑σ)^[i] x)
omit [Finite α] in
theorem isFR_unique {x y y' : α} (h : IsFR σ P x y) (h' : IsFR σ P x y') : y = y' := by
  obtain ⟨j, hj, rfl, hP, hI⟩ := h
  obtain ⟨j', hj', rfl, hP', hI'⟩ := h'
  rcases lt_trichotomy j j' with hlt | rfl | hgt
  · exact absurd hP (hI' j hj hlt)
  · rfl
  · exact absurd hP' (hI j' hj' hgt)
theorem exists_isFR {x : α} (hx : P x) : ∃ y, IsFR σ P x y := by
  classical
  have ex : ∃ j, 0 < j ∧ P ((⇑σ)^[j] x) :=
    ⟨minimalPeriod σ x, periodic_pos σ x, by rw [iter_period]; exact hx⟩
  refine ⟨_, Nat.find ex, (Nat.find_spec ex).1, rfl, (Nat.find_spec ex).2, fun i hi hij hP => ?_⟩
  exact Nat.find_min ex hij ⟨hi, hP⟩
open Classical in
noncomputable def frFun (x : α) : α :=
  if h : P x then Classical.choose (exists_isFR σ P h) else x
theorem frFun_spec {x : α} (hx : P x) : IsFR σ P x (frFun σ P x) := by
  unfold frFun; simp only [hx, dite_true]; exact Classical.choose_spec (exists_isFR σ P hx)
theorem frFun_of_not {x : α} (hx : ¬ P x) : frFun σ P x = x := by
  unfold frFun; simp only [hx, dite_false]
theorem frFun_injective : Injective (frFun σ P) := by
  intro x y hxy
  by_cases hx : P x <;> by_cases hy : P y
  · obtain ⟨j, hj, ex, -, hI⟩ := frFun_spec σ P hx
    obtain ⟨j', hj', ey, -, hI'⟩ := frFun_spec σ P hy
    rw [hxy] at ex
    rw [ex] at ey
    rcases lt_trichotomy j j' with hlt | rfl | hgt
    · have : (⇑σ)^[j] x = (⇑σ)^[j] ((⇑σ)^[j' - j] y) := by
        rw [← iterate_add_apply, show j + (j' - j) = j' by omega]; exact ey
      have := (σ.injective.iterate j) this
      exact absurd (this ▸ hx) (hI' (j' - j) (by omega) (by omega))
    · exact (σ.injective.iterate j) ey
    · have : (⇑σ)^[j'] y = (⇑σ)^[j'] ((⇑σ)^[j - j'] x) := by
        rw [← iterate_add_apply, show j' + (j - j') = j by omega]; exact ey.symm
      have := (σ.injective.iterate j') this
      exact absurd (this ▸ hy) (hI (j - j') (by omega) (by omega))
  · obtain ⟨_, _, _, hP, _⟩ := frFun_spec σ P hx
    rw [hxy, frFun_of_not σ P hy] at hP; exact absurd hP hy
  · obtain ⟨_, _, _, hP, _⟩ := frFun_spec σ P hy
    rw [← hxy, frFun_of_not σ P hx] at hP; exact absurd hP hx
  · rwa [frFun_of_not σ P hx, frFun_of_not σ P hy] at hxy
noncomputable def frPerm : Perm α :=
  Equiv.ofBijective (frFun σ P) (Finite.injective_iff_bijective.1 (frFun_injective σ P))
theorem frPerm_of_not {x : α} (hx : ¬ P x) : frPerm σ P x = x := frFun_of_not σ P hx
theorem isFR_frPerm {x : α} (hx : P x) : IsFR σ P x (frPerm σ P x) := frFun_spec σ P hx
theorem frPerm_eq {x y : α} (hx : P x) (h : IsFR σ P x y) : frPerm σ P x = y :=
  isFR_unique σ P (isFR_frPerm σ P hx) h
theorem frPerm_mem_iff (x : α) : P (frPerm σ P x) ↔ P x := by
  by_cases hx : P x
  · exact ⟨fun _ => hx, fun _ => (isFR_frPerm σ P hx).choose_spec.2.2.1⟩
  · rw [frPerm_of_not σ P hx]
theorem frPerm_eq_of_mem {x : α} (hx : P x) (h : P (σ x)) : frPerm σ P x = σ x :=
  frPerm_eq σ P hx ⟨1, by omega, rfl, h, fun i hi h1 => absurd h1 (by omega)⟩
theorem sameCycle_of_frPerm {x y : α} (h : (frPerm σ P).SameCycle x y) : σ.SameCycle x y := by
  refine sameCycle_rec (frPerm σ P) (R := σ.SameCycle) ⟨fun _ => Perm.SameCycle.refl _ _,
    fun h => h.symm, fun h1 h2 => h1.trans h2⟩ (fun z => ?_) h
  by_cases hz : P z
  · obtain ⟨j, -, hj, -⟩ := isFR_frPerm σ P hz
    rw [hj]; exact sameCycle_iter σ j z
  · rw [frPerm_of_not σ P hz]
variable [DecidableEq α]
def skip1 (τ : Perm α) (x₀ : α) : Perm α := swap x₀ (τ x₀) * τ
theorem frPerm_skip (x₀ : α) :
    frPerm σ (fun z => P z ∧ z ≠ x₀) = skip1 (frPerm σ P) x₀ := by
  set τ := frPerm σ P
  by_cases h0 : P x₀
  swap
  · have hQ : (fun z => P z ∧ z ≠ x₀) = P := by
      funext z; apply propext; exact ⟨fun h => h.1, fun h => ⟨h, fun e => h0 (e ▸ h)⟩⟩
    rw [hQ]; ext z
    show τ z = swap x₀ (τ x₀) (τ z)
    rw [frPerm_of_not σ P h0, swap_self]; rfl
  ext z
  show frPerm σ _ z = swap x₀ (τ x₀) (τ z)
  have hτ0 : P (τ x₀) := (frPerm_mem_iff σ P x₀).2 h0
  by_cases hQ : P z ∧ z ≠ x₀
  · obtain ⟨j, hj, hjz, hPz, hI⟩ := isFR_frPerm σ P hQ.1
    apply frPerm_eq σ _ hQ
    have hne : τ z ≠ τ x₀ := fun e => hQ.2 (τ.injective e)
    by_cases hz0 : τ z = x₀
    · rw [hz0, swap_apply_left]
      obtain ⟨j', hj', hj'x, hP', hI'⟩ := isFR_frPerm σ P h0
      refine ⟨j' + j, by omega, ?_, ⟨hP', fun e => hne (hz0.trans e.symm)⟩, fun i hi hij => ?_⟩
      · rw [iterate_add_apply, ← hjz, hz0]; exact hj'x
      · rcases lt_trichotomy i j with h1 | rfl | h1
        · exact fun h => hI i hi h1 h.1
        · rw [← hjz, hz0]; exact fun h => h.2 rfl
        · have : (⇑σ)^[i] z = (⇑σ)^[i - j] x₀ := by
            rw [← hz0, hjz, ← iterate_add_apply, show i - j + j = i by omega]
          rw [this]; exact fun h => hI' (i - j) (by omega) (by omega) h.1
    · rw [swap_apply_of_ne_of_ne hz0 hne]
      exact ⟨j, hj, hjz, ⟨hPz, hz0⟩, fun i hi hij h => hI i hi hij h.1⟩
  · rw [frPerm_of_not σ _ hQ]
    by_cases hz : z = x₀
    · subst hz; rw [swap_apply_right]
    · have hPz : ¬ P z := fun h => hQ ⟨h, hz⟩
      rw [frPerm_of_not σ P hPz]
      refine (swap_apply_of_ne_of_ne hz ?_).symm
      intro e; rw [e] at hPz; exact hPz hτ0
end FCT
end

-- FCT.Contract
section
namespace FCT
open Equiv Function Relation
universe u
namespace Map
variable {D : Type u}
theorem ext_ef {M N : Map D} (he : M.e = N.e) (hf : M.f = N.f) : M = N := by
  obtain ⟨e, n, f, h⟩ := M
  obtain ⟨e', n', f', h'⟩ := N
  simp only at he hf
  subst he hf
  have : n = n' := by
    ext x
    have h1 := h (e⁻¹ (f⁻¹ x))
    have h2 := h' (e⁻¹ (f⁻¹ x))
    rw [show f (e (e⁻¹ (f⁻¹ x))) = x by simp] at h1 h2
    rw [h1, h2]
  subst this; rfl
variable [DecidableEq D] (M : Map D)
theorem isoNF_f {y : D} (hy : M.e y = y) : (M.isoNF y).f = skip1 M.f y := by
  unfold isoNF skip1
  split_ifs with h
  · have : M.f y = y := by
      rw [M.f_eq_inv_n_of_e hy]
      conv_lhs => rw [← h]
      simp
    rw [this, swap_self]; rfl
  · show swap y (M.n⁻¹ y) * M.f = _
    rw [M.f_eq_inv_n_of_e hy]
theorem contractIso_e (x : D) : (M.contractIso x).e = M.e * swap x (M.e x) := by
  unfold contractIso; rw [isoNF_e, isoNF_e]; rfl
theorem contractIso_f (x : D) (hx : M.e (M.e x) = x) :
    (M.contractIso x).f = skip1 (skip1 M.f x) (M.e x) := by
  unfold contractIso
  have h1 : (M.stepEN x (M.e x)).e x = x := by
    show M.e (swap x (M.e x) x) = x; rw [swap_apply_left, hx]
  have h2 : ((M.stepEN x (M.e x)).isoNF x).e (M.e x) = M.e x := by
    rw [isoNF_e]; show M.e (swap x (M.e x) (M.e x)) = M.e x; rw [swap_apply_right]
  rw [isoNF_f _ h2, isoNF_f _ h1]; rfl
theorem defect_contractIso_le [Finite D] (x : D) (hx1 : M.e (M.e x) = x) (hx2 : M.e x ≠ x) :
    (M.contractIso x).defect ≤ M.defect := by
  have hxy : x ≠ M.e x := Ne.symm hx2
  have hsc : M.e.SameCycle x (M.e x) := (Perm.SameCycle.refl _ _).apply_right
  have f1 : (M.stepEN x (M.e x)).e x = x := by
    show M.e (swap x (M.e x) x) = x; rw [swap_apply_left, hx1]
  have f2 : (M.stepEN x (M.e x)).e (M.e x) = M.e x := by
    show M.e (swap x (M.e x) (M.e x)) = M.e x; rw [swap_apply_right]
  have s1 : (M.stepEN x (M.e x)).defect ≤ M.defect := by
    by_cases hl : M.n.SameCycle x (M.e x)
    · exact defect_stepEN_le M x (M.e x) hxy hsc hl
    apply le_of_eq
    apply defect_stepEN_eq_of_split_merge M x (M.e x) hsc hl hxy
    apply conn_of_sameCycle_n
    show (swap x (M.e x) * M.n).SameCycle x (M.e x)
    rw [swap_mul_eq_mul_swap]
    set p := M.n⁻¹ x
    set q := M.n⁻¹ (M.e x)
    have hpq : ¬ M.n.SameCycle p q := by
      intro h; apply hl
      have := (Perm.sameCycle_apply_left.2 (Perm.sameCycle_apply_right.2 h))
      simpa [p, q] using this
    have h := sameCycle_swapR_of_not M.n p q hpq
    have h2 := Perm.sameCycle_apply_left.2 (Perm.sameCycle_apply_right.2 h)
    have ep : (M.n * swap p q) p = M.e x := by simp [p, q]
    have eq : (M.n * swap p q) q = x := by simp [p, q]
    unfold swapR at h2
    rw [ep, eq] at h2
    exact h2.symm
  have s2 := (M.stepEN x (M.e x)).defect_isoNF_le f1
  have s3 := ((M.stepEN x (M.e x)).isoNF x).defect_isoNF_le (x := M.e x)
    (by rw [isoNF_e]; exact f2)
  have s3' : (M.contractIso x).defect ≤ ((M.stepEN x (M.e x)).isoNF x).defect := s3
  omega
variable [Finite D]
noncomputable def ctr (K : D → Prop) : Map D :=
  ⟨frPerm M.e K, (frPerm M.f K * frPerm M.e K)⁻¹, frPerm M.f K, fun x => by simp⟩
def EClosed (K : D → Prop) : Prop := ∀ z, K (M.e z) ↔ K z
theorem ctr_e_of_mem (_hp : M.Plain) {K : D → Prop} (hK : M.EClosed K) {z : D} (hz : K z) :
    (M.ctr K).e z = M.e z :=
  frPerm_eq_of_mem M.e K hz ((hK z).2 hz)
theorem ctr_e_of_not {K : D → Prop} {z : D} (hz : ¬ K z) : (M.ctr K).e z = z :=
  frPerm_of_not M.e K hz
theorem ctr_iso {K : D → Prop} {z : D} (hz : ¬ K z) :
    (M.ctr K).e z = z ∧ (M.ctr K).n z = z ∧ (M.ctr K).f z = z := by
  have he : (M.ctr K).e z = z := frPerm_of_not M.e K hz
  have hf : (M.ctr K).f z = z := frPerm_of_not M.f K hz
  refine ⟨he, ?_, hf⟩
  have := (M.ctr K).nfe z
  rwa [he, hf] at this
theorem ctr_true : M.ctr (fun _ => True) = M := by
  apply ext_ef
  · ext z; exact frPerm_eq_of_mem M.e (fun _ => True) (x := z) trivial trivial
  · ext z; exact frPerm_eq_of_mem M.f (fun _ => True) (x := z) trivial trivial
def keepL : List D → D → Prop
  | [], _ => True
  | x :: L, z => (keepL L z ∧ z ≠ x) ∧ z ≠ M.e x
theorem keepL_eclosed (hp : M.Plain) (L : List D) : M.EClosed (M.keepL L) := by
  induction L with
  | nil => intro z; simp [keepL]
  | cons x L ih =>
    intro z
    simp only [keepL]
    rw [ih z]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨h1, fun e => h3 (by rw [e])⟩, fun e => h2 (by rw [e, (hp x).1])⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨h1, fun e => h3 (by rw [← e, (hp z).1])⟩, fun e => h2 (M.e.injective e)⟩
theorem ctr_cons (hp : M.Plain) (L : List D) (x : D) (hx : M.keepL L x) :
    M.ctr (M.keepL (x :: L)) = (M.ctr (M.keepL L)).contractIso x := by
  have hK := M.keepL_eclosed hp L
  have hex : (M.ctr (M.keepL L)).e x = M.e x := M.ctr_e_of_mem hp hK hx
  apply ext_ef
  · rw [contractIso_e, hex]
    ext z
    show frPerm M.e (M.keepL (x :: L)) z = (frPerm M.e (M.keepL L)) (swap x (M.e x) z)
    by_cases hzx : z = x
    · subst hzx
      rw [swap_apply_left, frPerm_of_not M.e _ (fun h => h.1.2 rfl),
        frPerm_eq_of_mem M.e _ ((hK z).2 hx) (by rw [(hp z).1]; exact hx), (hp z).1]
    by_cases hzy : z = M.e x
    · subst hzy
      rw [swap_apply_right, frPerm_of_not M.e _ (fun h => h.2 rfl)]
      exact (M.ctr_e_of_mem hp hK hx).symm
    rw [swap_apply_of_ne_of_ne hzx hzy]
    by_cases hz : M.keepL L z
    · have hz' : M.keepL (x :: L) z := ⟨⟨hz, hzx⟩, hzy⟩
      rw [frPerm_eq_of_mem M.e _ hz' ((M.keepL_eclosed hp (x :: L) z).2 hz')]
      exact (M.ctr_e_of_mem hp hK hz).symm
    · rw [frPerm_of_not M.e _ (fun h => hz h.1.1)]
      exact (M.ctr_e_of_not hz).symm
  · have hx1 : (M.ctr (M.keepL L)).e ((M.ctr (M.keepL L)).e x) = x := by
      rw [hex]; exact (M.ctr_e_of_mem hp hK ((hK x).2 hx)).trans (hp x).1
    rw [contractIso_f _ x hx1, hex]
    show frPerm M.f (M.keepL (x :: L)) = _
    have : M.keepL (x :: L) = fun z => (fun z => M.keepL L z ∧ z ≠ x) z ∧ z ≠ M.e x := rfl
    rw [this, frPerm_skip, frPerm_skip]; rfl
theorem defect_ctr_keepL_le (hp : M.Plain) (L : List D) :
    (M.ctr (M.keepL L)).defect ≤ M.defect := by
  induction L with
  | nil => show (M.ctr fun _ => True).defect ≤ _; rw [ctr_true]
  | cons x L ih =>
    by_cases hx : M.keepL L x
    · rw [M.ctr_cons hp L x hx]
      have hK := M.keepL_eclosed hp L
      have hex : (M.ctr (M.keepL L)).e x = M.e x := M.ctr_e_of_mem hp hK hx
      refine le_trans (defect_contractIso_le _ x ?_ ?_) ih
      · rw [hex]; exact (M.ctr_e_of_mem hp hK ((hK x).2 hx)).trans (hp x).1
      · rw [hex]; exact (hp x).2
    · have : M.keepL (x :: L) = M.keepL L := by
        funext z; apply propext
        refine ⟨fun h => h.1.1, fun h => ⟨⟨h, fun e => hx (e ▸ h)⟩, fun e => ?_⟩⟩
        exact hx ((M.keepL_eclosed hp L x).1 (e ▸ h))
      rw [this]; exact ih
theorem defect_ctr_le (hp : M.Plain) {K : D → Prop} (hK : M.EClosed K) :
    (M.ctr K).defect ≤ M.defect := by
  classical
  have : Fintype D := Fintype.ofFinite D
  set L := (Finset.univ.filter (fun z => ¬ K z)).toList
  have hL : M.keepL L = K := by
    have key : ∀ (L' : List D), M.keepL L' = fun z => ∀ y ∈ L', z ≠ y ∧ z ≠ M.e y := by
      intro L'
      induction L' with
      | nil => funext z; simp [keepL]
      | cons x L' ih =>
        funext z; simp only [keepL, ih, List.mem_cons, forall_eq_or_imp]; apply propext; tauto
    rw [key]; funext z; apply propext
    constructor
    · intro h; by_contra hz
      exact (h z (by simp [L, hz])).1 rfl
    · intro hz y hy
      have hy' : ¬ K y := by simpa [L] using hy
      refine ⟨fun e => hy' (e ▸ hz), fun e => hy' ?_⟩
      rw [← hK y, ← e]; exact hz
  rw [← hL]; exact M.defect_ctr_keepL_le hp L
theorem ctr_invariant (K : D → Prop) : (M.ctr K).Invariant K :=
  invariant_of_iso K fun _ hz => M.ctr_iso hz
noncomputable def shrink (K : D → Prop) : Map {z // K z} := (M.ctr K).restrict (M.ctr_invariant K)
theorem shrink_e (hp : M.Plain) {K : D → Prop} (hK : M.EClosed K) (z : {z // K z}) :
    ((M.shrink K).e z).1 = M.e z.1 := M.ctr_e_of_mem hp hK z.2
theorem shrink_f (K : D → Prop) (z : {z // K z}) :
    ((M.shrink K).f z).1 = frPerm M.f K z.1 := rfl
theorem planar_shrink (hp : M.Plain) {K : D → Prop} (hK : M.EClosed K) (hM : M.Planar) :
    (M.shrink K).Planar := by
  classical
  rw [planar_iff_defect] at hM ⊢
  unfold shrink
  rw [defect_drop_isolated _ (fun _ hz => M.ctr_iso hz)]
  have := M.defect_ctr_le hp hK
  omega
theorem plain_shrink (hp : M.Plain) {K : D → Prop} (hK : M.EClosed K) : (M.shrink K).Plain := by
  intro z
  refine ⟨Subtype.ext ?_, fun h => (hp z.1).2 ?_⟩
  · rw [shrink_e M hp hK, shrink_e M hp hK]; exact (hp z.1).1
  · rw [← shrink_e M hp hK, h]
theorem bridgeless_shrink (hp : M.Plain) {K : D → Prop} (hK : M.EClosed K)
    (hb : M.Bridgeless) : (M.shrink K).Bridgeless := by
  intro z h
  apply hb z.1
  have h1 : (frPerm M.f K).SameCycle z.1 ((M.shrink K).e z).1 :=
    (Perm.sameCycle_subtypePerm (h := (M.ctr_invariant K).f)).1 h
  rw [shrink_e M hp hK] at h1
  exact sameCycle_of_frPerm M.f K h1
end Map
end FCT
end

-- FCT.Faces
section
namespace FCT
open Equiv Function
universe u
section PermFaces
variable {α : Type u} [Finite α] [DecidableEq α] (σ : Perm α)
theorem frPerm_true : frPerm σ (fun _ => True) = σ := by
  ext x; exact frPerm_eq_of_mem σ (fun _ => True) (x := x) trivial trivial
theorem ncyc_skip1_le (τ : Perm α) (x₀ : α) : ncyc (skip1 τ x₀) ≤ ncyc τ + 1 := by
  unfold skip1
  by_cases h : τ x₀ = x₀
  · rw [h, swap_self, ← Equiv.Perm.one_def, one_mul]; omega
  · rw [ncyc_swapL_split τ x₀ (τ x₀) (Ne.symm h) ⟨1, by simp⟩]
theorem ncyc_frPerm_finset (z : α) : ∀ S : Finset α,
    ncyc (frPerm σ (fun y => y ∉ S)) ≤ ncyc σ + S.card ∧
    ((∀ i, (⇑σ)^[i] z ∈ S) → ncyc (frPerm σ (fun y => y ∉ S)) + 1 ≤ ncyc σ + S.card) := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨?_, fun h => absurd (h 0) (by simp)⟩
    have : (fun y : α => y ∉ (∅ : Finset α)) = fun _ => True := by funext y; simp
    rw [this, frPerm_true]; simp
  | @insert x₀ S hx ih =>
    have hP : (fun y => y ∉ insert x₀ S) = fun y => (y ∉ S) ∧ y ≠ x₀ := by
      funext y; simp [and_comm]
    rw [hP, frPerm_skip, Finset.card_insert_of_notMem hx]
    set τ := frPerm σ (fun y => y ∉ S)
    have hA := ncyc_skip1_le τ x₀
    refine ⟨by omega, fun hall => ?_⟩
    by_cases hS : ∀ i, (⇑σ)^[i] z ∈ S
    · have := ih.2 hS; omega
    · push Not at hS
      obtain ⟨i0, hi0⟩ := hS
      have hx0 : (⇑σ)^[i0] z = x₀ := by
        have := hall i0; rw [Finset.mem_insert] at this; tauto
      have hfix : τ x₀ = x₀ := by
        obtain ⟨j, _, hj, hP', _⟩ := isFR_frPerm σ (fun y => y ∉ S) (x := x₀) hx
        have hm : (⇑σ)^[j] x₀ ∈ insert x₀ S := by
          have := hall (j + i0); rwa [Function.iterate_add_apply, hx0] at this
        rw [Finset.mem_insert] at hm
        rcases hm with h | h
        · rw [hj, h]
        · exact absurd (hj ▸ h) hP'
      have hsk : skip1 τ x₀ = τ := by
        unfold skip1; rw [hfix, swap_self, ← Equiv.Perm.one_def, one_mul]
      rw [hsk]; have := ih.1; omega
end PermFaces
namespace Map
variable {D : Type u} [DecidableEq D] [Finite D] (M : Map D)
theorem faces_shrink_lt (K : D → Prop) [DecidablePred K] {z : D}
    (hz : ∀ i, ¬ K ((⇑M.f)^[i] z)) : orbits (M.shrink K).f < orbits M.f := by
  classical
  have : Fintype D := Fintype.ofFinite D
  set S : Finset D := Finset.univ.filter (fun y => ¬ K y)
  have hKS : (fun y => y ∉ S) = K := by funext y; simp [S]
  have h1 := (ncyc_frPerm_finset M.f z S).2 (fun i => by simp [S, hz i])
  rw [hKS] at h1
  have hinv : ∀ x, K (frPerm M.f K x) ↔ K x := frPerm_mem_iff M.f K
  have hsplit := ncyc_split (frPerm M.f K) K hinv
  have hid : ncyc ((frPerm M.f K).subtypePerm (p := fun x => ¬ K x)
      (fun x => not_congr (hinv x))) = Nat.card {x // ¬ K x} := by
    have : (frPerm M.f K).subtypePerm (p := fun x => ¬ K x) (fun x => not_congr (hinv x)) = 1 := by
      ext x; simp [frPerm_of_not M.f K x.2]
    rw [this, ncyc_one]
  have hcard : S.card = Nat.card {x // ¬ K x} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsh : orbits (M.shrink K).f = ncyc ((frPerm M.f K).subtypePerm hinv) := rfl
  rw [hsh, orbits_eq]
  omega
end Map
end FCT
end

-- FCT.Bulk.GlueSem
section
namespace FCT.Bulk
open Glue
theorem fromDigits_digit {W x : ℕ} (hx : x < 3 ^ W) : fromDigits (fun r => digit x r) W = x :=
  eq_of_digits W _ _ (fromDigits_lt _ (fun q => digit_lt x q) W) hx
    (fun q hq => digit_fromDigits _ (fun q => digit_lt x q) W q hq)
theorem fromDigits_update (f : ℕ → ℕ) (p b : ℕ) :
    ∀ r, p < r → fromDigits (Function.update f p b) r + f p * 3 ^ p = fromDigits f r + b * 3 ^ p
  | 0, h => absurd h (by omega)
  | r + 1, h => by
    simp only [fromDigits]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
    · have ih := fromDigits_update f p b r h'
      rw [Function.update_of_ne (by omega)]
      omega
    · subst h'
      rw [fromDigits_congr (Function.update f p b) f p
        (fun q hq => Function.update_of_ne (by omega) _ _), Function.update_self]
      ring
theorem testBit_gmv_aux {S s s' w : ℕ} (h : (Nat.shiftLeft (Nat.shiftRight S s) s').testBit w = true) :
    s' ≤ w ∧ S.testBit (s + (w - s')) = true := by
  change ((S >>> s) <<< s').testBit w = true at h
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_shiftRight] at h
  exact h
theorem gmv_spec {W p a q b a' b' S w : ℕ} (hW : W ≤ 40) (hp : p < W) (hq : q < W) (hpq : p ≠ q)
    (ha : a < 3) (hb : b < 3) (h : (gmv W p a q b a' b' S).testBit w = true) :
    ∃ w0, S.testBit w0 = true ∧ w0 < 3 ^ W ∧ digit w0 p = a ∧ digit w0 q = b ∧
      w = fromDigits (Function.update (Function.update (fun r => digit w0 r) p a') q b') W := by
  unfold gmv at h
  obtain ⟨hle, h⟩ := testBit_gmv_aux h
  set w0 := a * 3 ^ p + b * 3 ^ q + (w - (a' * 3 ^ p + b' * 3 ^ q)) with hw0
  change (S &&& plane W p a &&& plane W q b).testBit w0 = true at h
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true,
    testBit_plane hW hp ha, testBit_plane hW hq hb] at h
  simp only [decide_eq_true_eq] at h
  obtain ⟨⟨hS, hlt, hdp⟩, -, hdq⟩ := h
  refine ⟨w0, hS, hlt, hdp, hdq, ?_⟩
  have e0 := fromDigits_digit hlt
  have e1 := fromDigits_update (fun r => digit w0 r) p a' W hp
  have e2 := fromDigits_update (Function.update (fun r => digit w0 r) p a') q b' W hq
  rw [Function.update_of_ne (Ne.symm hpq)] at e2
  rw [hdp] at e1; rw [hdq] at e2; rw [e0] at e1
  omega
theorem gmv1_spec {W p a a' S w : ℕ} (hW : W ≤ 40) (hp : p < W) (ha : a < 3)
    (h : (gmv1 W p a a' S).testBit w = true) :
    ∃ w0, S.testBit w0 = true ∧ w0 < 3 ^ W ∧ digit w0 p = a ∧
      w = fromDigits (Function.update (fun r => digit w0 r) p a') W := by
  unfold gmv1 at h
  obtain ⟨hle, h⟩ := testBit_gmv_aux h
  set w0 := a * 3 ^ p + (w - a' * 3 ^ p) with hw0
  change (S &&& plane W p a).testBit w0 = true at h
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_plane hW hp ha] at h
  simp only [decide_eq_true_eq] at h
  obtain ⟨hS, hlt, hdp⟩ := h
  refine ⟨w0, hS, hlt, hdp, ?_⟩
  have e0 := fromDigits_digit hlt
  have e1 := fromDigits_update (fun r => digit w0 r) p a' W hp
  rw [hdp, e0] at e1
  omega
theorem testBit_foldl_lor {α : Type} (F : α → ℕ) (w : ℕ) :
    ∀ (l : List α) (z : ℕ), (l.foldl (fun acc x => Nat.lor acc (F x)) z).testBit w = true →
      z.testBit w = true ∨ ∃ x ∈ l, (F x).testBit w = true
  | [], z, h => Or.inl h
  | x :: l, z, h => by
    rcases testBit_foldl_lor F w l _ h with h | ⟨y, hy, h⟩
    · change (z ||| F x).testBit w = true at h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨x, by simp, h⟩
    · exact Or.inr ⟨y, by simp [hy], h⟩
theorem foldl_lor_zero {α : Type} (F : α → ℕ) (w : ℕ) (l : List α)
    (h : (l.foldl (fun acc x => Nat.lor acc (F x)) 0).testBit w = true) :
    ∃ x ∈ l, (F x).testBit w = true := by
  rcases testBit_foldl_lor F w l 0 h with h | h
  · simp at h
  · exact h
theorem digit_upd {W : ℕ} {f : ℕ → ℕ} (hf : ∀ r, f r < 3) {q : ℕ} (hq : q < W) :
    digit (fromDigits f W) q = f q := digit_fromDigits f hf W q hq
theorem testBit_deadFrom {W : ℕ} (hW : W ≤ 40) : ∀ f q, W ≤ f + q → ∀ w,
    (deadFrom W f q).testBit w = true → w < 3 ^ W ∧ ∀ r, q ≤ r → r < W → digit w r = 0
  | 0, q, h, w, hb => by
    simp only [deadFrom, testBit_ones, decide_eq_true_eq] at hb
    exact ⟨hb, fun r h1 h2 => by omega⟩
  | f + 1, q, h, w, hb => by
    simp only [deadFrom] at hb
    cases hc : Nat.ble W q with
    | true =>
      rw [hc] at hb
      simp only [testBit_ones, decide_eq_true_eq] at hb
      have := Nat.ble_eq.mp hc
      exact ⟨hb, fun r h1 h2 => by omega⟩
    | false =>
      rw [hc] at hb
      have hqW : q < W := by
        have : ¬ W ≤ q := fun h' => by rw [Nat.ble_eq_true_of_le h'] at hc; exact absurd hc (by simp)
        omega
      change (plane W q 0 &&& deadFrom W f (q + 1)).testBit w = true at hb
      rw [Nat.testBit_and, Bool.and_eq_true, testBit_plane hW hqW (by norm_num)] at hb
      simp only [decide_eq_true_eq] at hb
      obtain ⟨⟨hlt, h0⟩, hb⟩ := hb
      obtain ⟨-, hr⟩ := testBit_deadFrom hW f (q + 1) (by omega) w hb
      refine ⟨hlt, fun r h1 h2 => ?_⟩
      rcases Nat.eq_or_lt_of_le h1 with e | e
      · rw [← e]; exact h0
      · exact hr r (by omega) h2
theorem init_spec {W w : ℕ} (hW : W ≤ 40) (h3 : 3 ≤ W) (h : (init W).testBit w = true) :
    w < 3 ^ W ∧ (∀ r, 3 ≤ r → r < W → digit w r = 0) ∧
      ∃ ab ∈ pairs, digit w 0 = ab.1 - 1 ∧ digit w 1 = ab.2 - 1 ∧ digit w 2 = (ab.1 ^^^ ab.2) - 1 := by
  unfold init at h
  obtain ⟨ab, hab, h⟩ := foldl_lor_zero _ w _ h
  have hl : ab.1 - 1 < 3 ∧ ab.2 - 1 < 3 ∧ (ab.1 ^^^ ab.2) - 1 < 3 := by
    simp only [pairs, List.mem_cons, List.mem_nil_iff, or_false] at hab
    rcases hab with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  change (deadFrom W W 3 &&& plane W 0 (ab.1 - 1) &&& plane W 1 (ab.2 - 1) &&&
    plane W 2 ((ab.1 ^^^ ab.2) - 1)).testBit w = true at h
  simp only [Nat.testBit_and, Bool.and_eq_true, testBit_plane hW (show 0 < W by omega) hl.1,
    testBit_plane hW (show 1 < W by omega) hl.2.1, testBit_plane hW (show 2 < W by omega) hl.2.2,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨hd, ⟨hlt, h0⟩⟩, -, h1⟩, -, h2⟩ := h
  obtain ⟨-, hr⟩ := testBit_deadFrom hW W 3 (by omega) w hd
  exact ⟨hlt, hr, ab, hab, h0, h1, h2⟩
end FCT.Bulk
end

-- FCT.Bulk.GluePlan
section
namespace FCT.Bulk
open Glue
structure PSt where
  bd : ℕ → ℕ × ℕ
  lv : ℕ → Bool
  E : List (ℕ × ℕ)
def okY (W : ℕ) (s : PSt) (p p2 x : ℕ) : Bool :=
  decide (p < W) && decide (p2 < W) && (p != p2) && s.lv p && !s.lv p2 &&
  s.E.all (fun e => e.1 != x && e.2 != x) &&
  (List.range W).all (fun q => !s.lv q || ((s.bd q).1 != x && (s.bd q).2 != x))
def doY (s : PSt) (p p2 x : ℕ) : PSt :=
  ⟨Function.update (Function.update s.bd p ((s.bd p).1, x)) p2 (x, (s.bd p).2),
   Function.update s.lv p2 true, ((s.bd p).1, x) :: (x, (s.bd p).2) :: s.E⟩
def okH (W : ℕ) (s : PSt) (p p2 : ℕ) : Bool :=
  decide (p < W) && decide (p2 < W) && (p != p2) && s.lv p && s.lv p2 && ((s.bd p).2 == (s.bd p2).1)
def doH (s : PSt) (p p2 : ℕ) : PSt :=
  ⟨Function.update s.bd p ((s.bd p).1, (s.bd p2).2), Function.update s.lv p2 false,
   ((s.bd p).1, (s.bd p2).2) :: s.E⟩
def okX (W : ℕ) (s : PSt) (p p2 x : ℕ) : Bool :=
  decide (p < W) && decide (p2 < W) && (p != p2) && s.lv p && s.lv p2 && ((s.bd p).2 == (s.bd p2).1) &&
  s.E.all (fun e => e.1 != x && e.2 != x) &&
  (List.range W).all (fun q => !s.lv q || ((s.bd q).1 != x && (s.bd q).2 != x))
def doX (s : PSt) (p p2 x : ℕ) : PSt :=
  ⟨Function.update (Function.update s.bd p ((s.bd p).1, x)) p2 (x, (s.bd p2).2), s.lv,
   ((s.bd p).1, x) :: (x, (s.bd p2).2) :: ((s.bd p).2, x) :: s.E⟩
def doS (s : PSt) (p q : ℕ) : PSt :=
  ⟨Function.update (Function.update s.bd p (s.bd q)) q (s.bd p),
   Function.update (Function.update s.lv p (s.lv q)) q (s.lv p), s.E⟩
def psim (W : ℕ) : List (ℕ × ℕ × ℕ) → List ℕ → PSt → Option PSt
  | [], _, s => some s
  | (t, p, p2) :: L, xs, s =>
    match t with
    | 0 => match xs with
      | [] => none
      | x :: xs' => if okY W s p p2 x then psim W L xs' (doY s p p2 x) else none
    | 1 => if okH W s p p2 then psim W L xs (doH s p p2) else none
    | _ => match xs with
      | [] => none
      | x :: xs' => if okX W s p p2 x then psim W L xs' (doX s p p2 x) else none
def pswaps (W : ℕ) : List (ℕ × ℕ) → PSt → Option PSt
  | [], s => some s
  | (p, q) :: L, s =>
    if decide (p < W) && decide (q < W) && (p != q) then pswaps W L (doS s p q) else none
def pinit (x0 x1 x2 : ℕ) : PSt :=
  ⟨fun q => if q = 0 then (x0, x1) else if q = 1 then (x1, x2) else if q = 2 then (x2, x0) else (0, 0),
   fun q => decide (q < 3), [(x0, x1), (x1, x2), (x2, x0)]⟩
def finOK (prs : List (ℕ × ℕ)) (W k : ℕ) (s : PSt) : Bool :=
  (List.range W).all (fun q => s.lv q == decide (q < k)) &&
  (List.range k).all (fun q => ((s.bd q).1 == q && (s.bd q).2 == (q + 1) % k) ||
    ((s.bd q).2 == q && (s.bd q).1 == (q + 1) % k)) &&
  prs.all (fun pq => decide (pq.1 < pq.2) && s.E.any (fun e => e == pq || e == (pq.2, pq.1)))
def planOK (prs : List (ℕ × ℕ)) (W k : ℕ) (ops : List (ℕ × ℕ × ℕ)) (xs : List ℕ)
    (sw : List (ℕ × ℕ)) : Bool :=
  decide (3 ≤ W) && decide (W ≤ 40) && decide (2 ≤ k) && decide (k ≤ W) &&
  match xs with
  | x0 :: x1 :: x2 :: xs' =>
    (x0 != x1) && (x0 != x2) && (x1 != x2) &&
    match psim W ops xs' (pinit x0 x1 x2) with
    | some s => match pswaps W sw s with
      | some s' => finOK prs W k s'
      | none => false
    | none => false
  | _ => false
def GInv (W S : ℕ) (s : PSt) : Prop :=
  ∀ w, S.testBit w = true → w < 3 ^ W ∧ ∃ col : ℕ → ℕ, (∀ x, col x < 4) ∧
    (∀ e ∈ s.E, col e.1 ≠ col e.2) ∧
    ∀ q < W, (s.lv q = true → digit w q + 1 = col (s.bd q).1 ^^^ col (s.bd q).2) ∧
      (s.lv q = false → digit w q = 0)
theorem pairs_cases {ab : ℕ × ℕ} (h : ab ∈ pairs) :
    ab = (1, 2) ∨ ab = (1, 3) ∨ ab = (2, 1) ∨ ab = (2, 3) ∨ ab = (3, 1) ∨ ab = (3, 2) := by
  simpa [pairs] using h
theorem upd_lt {f : ℕ → ℕ} (hf : ∀ r, f r < 3) {p c : ℕ} (hc : c < 3) :
    ∀ r, Function.update f p c r < 3 := by
  intro r; by_cases h : r = p
  · subst h; simp [hc]
  · rw [Function.update_of_ne h]; exact hf r
theorem inv_init {W : ℕ} (hW : W ≤ 40) (h3 : 3 ≤ W) {x0 x1 x2 : ℕ} (h01 : x0 ≠ x1) (h02 : x0 ≠ x2)
    (h12 : x1 ≠ x2) : GInv W (init W) (pinit x0 x1 x2) := by
  intro w hw
  obtain ⟨hlt, hdead, ab, hab, d0, d1, d2⟩ := init_spec hW h3 hw
  set col : ℕ → ℕ := fun x => if x = x0 then 0 else if x = x1 then ab.1 else
    if x = x2 then ab.1 ^^^ ab.2 else 0 with hcol
  have c0 : col x0 = 0 := by simp [hcol]
  have c1 : col x1 = ab.1 := by simp [hcol, Ne.symm h01]
  have c2 : col x2 = ab.1 ^^^ ab.2 := by simp [hcol, Ne.symm h02, Ne.symm h12]
  have hpc := pairs_cases hab
  refine ⟨hlt, col, ?_, ?_, ?_⟩
  · intro x
    simp only [hcol]
    rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl <;> split_ifs <;> decide
  · intro e he
    simp only [pinit, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl <;> simp only [c0, c1, c2] <;>
      rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro q hq
    refine ⟨fun hl => ?_, fun hl => ?_⟩
    · simp only [pinit, decide_eq_true_eq] at hl
      rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl
      · have : (pinit x0 x1 x2).bd 0 = (x0, x1) := rfl
        rw [this, d0]; simp only [c0, c1]
        rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      · have : (pinit x0 x1 x2).bd 1 = (x1, x2) := rfl
        rw [this, d1]; simp only [c1, c2]
        rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      · have : (pinit x0 x1 x2).bd 2 = (x2, x0) := rfl
        rw [this, d2]; simp only [c0, c2]
        rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · simp only [pinit, decide_eq_false_iff_not] at hl
      exact hdead q (by omega) hq
theorem y_facts {ab : ℕ × ℕ} (hab : ab ∈ pairs) : ∀ cu cv : ℕ, cu < 4 → cv < 4 → cu ^^^ cv = ab.1 →
    cu ≠ cu ^^^ ab.2 ∧ cu ^^^ ab.2 ≠ cv ∧ ab.2 - 1 + 1 = cu ^^^ (cu ^^^ ab.2) ∧
      (ab.1 ^^^ ab.2) - 1 + 1 = (cu ^^^ ab.2) ^^^ cv ∧ ab.1 - 1 < 3 ∧ ab.2 - 1 < 3 ∧
      (ab.1 ^^^ ab.2) - 1 < 3 ∧ cu ^^^ ab.2 < 4 := by
  have H : ∀ a b : ℕ, (a, b) ∈ pairs → ∀ cu cv : Fin 4, cu.val ^^^ cv.val = a →
      cu.val ≠ cu.val ^^^ b ∧ cu.val ^^^ b ≠ cv.val ∧ b - 1 + 1 = cu.val ^^^ (cu.val ^^^ b) ∧
      (a ^^^ b) - 1 + 1 = (cu.val ^^^ b) ^^^ cv.val ∧ a - 1 < 3 ∧ b - 1 < 3 ∧ (a ^^^ b) - 1 < 3 ∧
      cu.val ^^^ b < 4 := by
    intro a b h
    rcases pairs_cases h with h | h | h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h <;> decide
  intro cu cv hu hv hd
  exact H ab.1 ab.2 hab ⟨cu, hu⟩ ⟨cv, hv⟩ hd
theorem h_facts {ab : ℕ × ℕ} (hab : ab ∈ pairs) : ∀ cu cv cy : ℕ, cu < 4 → cv < 4 → cy < 4 →
    cu ^^^ cv = ab.1 → cv ^^^ cy = ab.2 →
    cu ≠ cy ∧ (ab.1 ^^^ ab.2) - 1 + 1 = cu ^^^ cy ∧ ab.1 - 1 < 3 ∧ ab.2 - 1 < 3 ∧
      (ab.1 ^^^ ab.2) - 1 < 3 := by
  have H : ∀ a b : ℕ, (a, b) ∈ pairs → ∀ cu cv cy : Fin 4, cu.val ^^^ cv.val = a →
      cv.val ^^^ cy.val = b → cu.val ≠ cy.val ∧ (a ^^^ b) - 1 + 1 = cu.val ^^^ cy.val ∧
      a - 1 < 3 ∧ b - 1 < 3 ∧ (a ^^^ b) - 1 < 3 := by
    intro a b h
    rcases pairs_cases h with h | h | h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h <;> decide
  intro cu cv cy hu hv hy h1 h2
  exact H ab.1 ab.2 hab ⟨cu, hu⟩ ⟨cv, hv⟩ ⟨cy, hy⟩ h1 h2
theorem pairs_ge1 {ab : ℕ × ℕ} (hab : ab ∈ pairs) : 1 ≤ ab.1 := by
  rcases pairs_cases hab with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem inv_Y {W S p p2 x : ℕ} {s : PSt} (hW : W ≤ 40) (hok : okY W s p p2 x = true)
    (hI : GInv W S s) : GInv W (stepY W p p2 S) (doY s p p2 x) := by
  simp only [okY, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.not_eq_true',
    List.all_eq_true, List.mem_range, Bool.or_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨hp, hp2⟩, hne⟩, hlp⟩, hlp2⟩, hE⟩, hB⟩ := hok
  intro w hw
  unfold stepY at hw
  obtain ⟨ab, hab, h⟩ := foldl_lor_zero _ w _ hw
  have hge := pairs_ge1 hab
  have ha1 : ab.1 - 1 < 3 := by rcases pairs_cases hab with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨w0, hS, hlt0, hd0p, hd0p2, rfl⟩ := gmv_spec hW hp hp2 hne ha1 (by norm_num) h
  obtain ⟨-, col, c4, cE, cS⟩ := hI w0 hS
  have hd : col (s.bd p).1 ^^^ col (s.bd p).2 = ab.1 := by
    have := (cS p hp).1 hlp; rw [hd0p] at this; omega
  have hux : (s.bd p).1 ≠ x := by
    rcases hB p hp with h | h
    · rw [hlp] at h; exact absurd h (by simp)
    · exact h.1
  have hvx : (s.bd p).2 ≠ x := by
    rcases hB p hp with h | h
    · rw [hlp] at h; exact absurd h (by simp)
    · exact h.2
  set u := (s.bd p).1 with hu
  set v := (s.bd p).2 with hv
  obtain ⟨f1, f2, f3, f4, -, hb2, hb3, hx4⟩ := y_facts hab _ _ (c4 u) (c4 v) hd
  set f := Function.update (Function.update (fun r => digit w0 r) p (ab.2 - 1)) p2
    ((ab.1 ^^^ ab.2) - 1) with hfdef
  have hf : ∀ r, f r < 3 := upd_lt (upd_lt (fun r => digit_lt w0 r) hb2) hb3
  set col' := Function.update col x (col u ^^^ ab.2) with hcol'
  have cu' : col' u = col u := Function.update_of_ne hux _ _
  have cv' : col' v = col v := Function.update_of_ne hvx _ _
  have cx' : col' x = col u ^^^ ab.2 := Function.update_self _ _ _
  refine ⟨fromDigits_lt _ hf W, col', ?_, ?_, ?_⟩
  · intro y
    by_cases hy : y = x
    · rw [hy, cx']; exact hx4
    · simp only [hcol', Function.update_apply, if_neg hy]; exact c4 y
  · intro e he
    simp only [doY, List.mem_cons] at he
    rcases he with rfl | rfl | he
    · rw [cu', cx']; exact f1
    · rw [cv', cx']; exact f2
    · have := hE e he
      simp only [hcol', Function.update_apply, if_neg this.1, if_neg this.2]; exact cE e he
  · intro q hq
    rw [digit_upd hf hq]
    by_cases hq2 : q = p2
    · subst hq2
      simp only [doY, Function.update_self, hfdef]
      refine ⟨fun _ => ?_, fun h => absurd h (by simp)⟩
      rw [cx', cv']; exact f4
    · by_cases hqp : q = p
      · subst hqp
        simp only [doY, Function.update_of_ne hq2, Function.update_self, hfdef]
        refine ⟨fun _ => ?_, fun h => by rw [hlp] at h; exact absurd h (by simp)⟩
        rw [cu', cx']; exact f3
      · simp only [doY, Function.update_of_ne hq2, Function.update_of_ne hqp, hfdef]
        refine ⟨fun hl => ?_, fun hl => (cS q hq).2 hl⟩
        have h1 := (cS q hq).1 hl
        rcases hB q hq with h | h
        · rw [hl] at h; exact absurd h (by simp)
        · simp only [hcol', Function.update_apply, if_neg h.1, if_neg h.2]; exact h1
theorem inv_H {W S p p2 : ℕ} {s : PSt} (hW : W ≤ 40) (hok : okH W s p p2 = true)
    (hI : GInv W S s) : GInv W (stepH W p p2 S) (doH s p p2) := by
  simp only [okH, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨hp, hp2⟩, hne⟩, hlp⟩, hlp2⟩, hshare⟩ := hok
  intro w hw
  unfold stepH at hw
  obtain ⟨ab, hab, h⟩ := foldl_lor_zero _ w _ hw
  have hge := pairs_ge1 hab
  have hb : ab.1 - 1 < 3 ∧ ab.2 - 1 < 3 ∧ 1 ≤ ab.2 := by
    rcases pairs_cases hab with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨w0, hS, hlt0, hd0p, hd0p2, rfl⟩ := gmv_spec hW hp hp2 hne hb.1 hb.2.1 h
  obtain ⟨-, col, c4, cE, cS⟩ := hI w0 hS
  have h1 : col (s.bd p).1 ^^^ col (s.bd p).2 = ab.1 := by
    have := (cS p hp).1 hlp; rw [hd0p] at this; omega
  have h2 : col (s.bd p).2 ^^^ col (s.bd p2).2 = ab.2 := by
    have := (cS p2 hp2).1 hlp2; rw [hd0p2, ← hshare] at this; omega
  obtain ⟨g1, g2, -, -, hb3⟩ := h_facts hab _ _ _ (c4 _) (c4 _) (c4 _) h1 h2
  set f := Function.update (Function.update (fun r => digit w0 r) p ((ab.1 ^^^ ab.2) - 1)) p2 0
    with hfdef
  have hf : ∀ r, f r < 3 := upd_lt (upd_lt (fun r => digit_lt w0 r) hb3) (by norm_num)
  refine ⟨fromDigits_lt _ hf W, col, c4, ?_, ?_⟩
  · intro e he
    simp only [doH, List.mem_cons] at he
    rcases he with rfl | he
    · exact g1
    · exact cE e he
  · intro q hq
    rw [digit_upd hf hq]
    by_cases hq2 : q = p2
    · subst hq2
      simp only [doH, Function.update_self, hfdef]
      exact ⟨fun h => absurd h (by simp), fun _ => by simp⟩
    · by_cases hqp : q = p
      · subst hqp
        simp only [doH, Function.update_of_ne hq2, Function.update_self, hfdef]
        exact ⟨fun _ => g2, fun h => by rw [hlp] at h; exact absurd h (by simp)⟩
      · simp only [doH, Function.update_of_ne hq2, Function.update_of_ne hqp, hfdef]
        exact cS q hq
theorem x_facts {c : ℕ × ℕ × ℕ × ℕ} (hc : c ∈ corners) : ∀ cu cv cw : ℕ, cu < 4 → cv < 4 → cw < 4 → cu ^^^ cv = c.1 → cv ^^^ cw = c.2.1 →
    ∃ cx < 4, cu ≠ cx ∧ cx ≠ cw ∧ cv ≠ cx ∧ c.2.2.1 - 1 + 1 = cu ^^^ cx ∧ c.2.2.2 - 1 + 1 = cx ^^^ cw := by
  have H : ∀ c ∈ corners, ∀ cu cv cw : Fin 4, cu.val ^^^ cv.val = c.1 → cv.val ^^^ cw.val = c.2.1 →
      ∃ cx : Fin 4, cu.val ≠ cx.val ∧ cx.val ≠ cw.val ∧ cv.val ≠ cx.val ∧ c.2.2.1 - 1 + 1 = cu.val ^^^ cx.val ∧ c.2.2.2 - 1 + 1 = cx.val ^^^ cw.val := by
    decide +kernel
  intro cu cv cw hu hv hw h1 h2
  obtain ⟨cx, h⟩ := H c hc ⟨cu, hu⟩ ⟨cv, hv⟩ ⟨cw, hw⟩ h1 h2
  exact ⟨cx, cx.2, h⟩
theorem corners_lt : ∀ c ∈ corners, 1 ≤ c.1 ∧ c.1 - 1 < 3 ∧ 1 ≤ c.2.1 ∧ c.2.1 - 1 < 3 ∧ c.2.2.1 - 1 < 3 ∧ c.2.2.2 - 1 < 3 := by decide
theorem inv_X {W S p p2 x : ℕ} {s : PSt} (hW : W ≤ 40) (hok : okX W s p p2 x = true)
    (hI : GInv W S s) : GInv W (stepX W p p2 S) (doX s p p2 x) := by
  simp only [okX, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.not_eq_true', beq_iff_eq,
    List.all_eq_true, List.mem_range, Bool.or_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hp, hp2⟩, hne⟩, hlp⟩, hlp2⟩, hshare⟩, hE⟩, hB⟩ := hok
  have hB : ∀ q < W, s.lv q = true → (s.bd q).1 ≠ x ∧ (s.bd q).2 ≠ x := fun q hq hl => by
    rcases hB q hq with h | h
    · rw [hl] at h; exact absurd h (by simp)
    · exact h
  intro w hw
  unfold stepX at hw
  obtain ⟨c, hc, h⟩ := foldl_lor_zero _ w _ hw
  obtain ⟨a1, a2, b1, b2, l1, l2⟩ := corners_lt c hc
  obtain ⟨w0, hS, hlt0, hd0p, hd0p2, rfl⟩ := gmv_spec hW hp hp2 hne a2 b2 h
  obtain ⟨-, col, c4, cE, cS⟩ := hI w0 hS
  have h1 : col (s.bd p).1 ^^^ col (s.bd p).2 = c.1 := by
    have := (cS p hp).1 hlp; rw [hd0p] at this; omega
  have h2 : col (s.bd p).2 ^^^ col (s.bd p2).2 = c.2.1 := by
    have := (cS p2 hp2).1 hlp2; rw [hd0p2, ← hshare] at this; omega
  obtain ⟨cx, hx4, f1, f2, f3, f4, f5⟩ := x_facts hc _ _ _ (c4 _) (c4 _) (c4 _) h1 h2
  set f := Function.update (Function.update (fun r => digit w0 r) p (c.2.2.1 - 1)) p2 (c.2.2.2 - 1) with hfdef
  have hf : ∀ r, f r < 3 := upd_lt (upd_lt (fun r => digit_lt w0 r) l1) l2
  set col' := Function.update col x cx with hcol'
  have co : ∀ {y}, y ≠ x → col' y = col y := fun h => Function.update_of_ne h _ _
  have cx' : col' x = cx := Function.update_self _ _ _
  refine ⟨fromDigits_lt _ hf W, col', ?_, ?_, ?_⟩
  · intro y
    by_cases hy : y = x
    · rw [hy, cx']; exact hx4
    · rw [co hy]; exact c4 y
  · intro e he
    simp only [doX, List.mem_cons] at he
    rcases he with rfl | rfl | rfl | he
    · rw [co (hB p hp hlp).1, cx']; exact f1
    · rw [co (hB p2 hp2 hlp2).2, cx']; exact f2
    · rw [co (hB p hp hlp).2, cx']; exact f3
    · rw [co (hE e he).1, co (hE e he).2]; exact cE e he
  · intro q hq
    rw [digit_upd hf hq]
    by_cases hq2 : q = p2
    · subst hq2
      simp only [doX, Function.update_self, hfdef]
      refine ⟨fun _ => ?_, fun h => by rw [hlp2] at h; exact absurd h (by simp)⟩
      rw [cx', co (hB q hq hlp2).2]; exact f5
    · by_cases hqp : q = p
      · subst hqp
        simp only [doX, Function.update_of_ne hq2, Function.update_self, hfdef]
        refine ⟨fun _ => ?_, fun h => by rw [hlp] at h; exact absurd h (by simp)⟩
        rw [cx', co (hB q hq hlp).1]; exact f4
      · simp only [doX, Function.update_of_ne hq2, Function.update_of_ne hqp, hfdef]
        refine ⟨fun hl => ?_, fun hl => (cS q hq).2 hl⟩
        rw [co (hB q hq hl).1, co (hB q hq hl).2]; exact (cS q hq).1 hl
theorem codes9_lt {ab : ℕ × ℕ} (h : ab ∈ codes9) : ab.1 < 3 ∧ ab.2 < 3 := by
  simp only [codes9, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem inv_S {W S p q : ℕ} {s : PSt} (hW : W ≤ 40) (hp : p < W) (hq : q < W) (hne : p ≠ q)
    (hI : GInv W S s) : GInv W (swapS W p q S) (doS s p q) := by
  intro w hw
  unfold swapS at hw
  obtain ⟨ab, hab, h⟩ := foldl_lor_zero _ w _ hw
  have hl := codes9_lt hab
  obtain ⟨w0, hS, hlt0, hd0p, hd0q, rfl⟩ := gmv_spec hW hp hq hne hl.1 hl.2 h
  obtain ⟨-, col, c4, cE, cS⟩ := hI w0 hS
  set f := Function.update (Function.update (fun r => digit w0 r) p ab.2) q ab.1 with hfdef
  have hf : ∀ r, f r < 3 := upd_lt (upd_lt (fun r => digit_lt w0 r) hl.2) hl.1
  refine ⟨fromDigits_lt _ hf W, col, c4, cE, ?_⟩
  intro r hr
  rw [digit_upd hf hr]
  by_cases hrq : r = q
  · subst hrq
    simp only [doS, Function.update_self, hfdef]
    rw [← hd0p]; exact cS p hp
  · by_cases hrp : r = p
    · subst hrp
      simp only [doS, Function.update_of_ne hrq, Function.update_self, hfdef]
      rw [← hd0q]; exact cS q hq
    · simp only [doS, Function.update_of_ne hrq, Function.update_of_ne hrp, hfdef]
      exact cS r hr
theorem inv_psim {W : ℕ} (hW : W ≤ 40) : ∀ (ops : List (ℕ × ℕ × ℕ)) (xs : List ℕ) (s s' : PSt) (S : ℕ),
    GInv W S s → psim W ops xs s = some s' → GInv W (run W ops S) s'
  | [], _, s, s', S, hI, h => by
    simp only [psim, Option.some.injEq] at h; subst h; exact hI
  | (t, p, p2) :: L, xs, s, s', S, hI, h => by
    simp only [psim] at h
    cases t with
    | zero =>
      cases xs with
      | nil => simp at h
      | cons x xs' =>
        simp only at h
        split_ifs at h with hok
        exact inv_psim hW L xs' _ s' _ (inv_Y hW hok hI) h
    | succ t =>
      cases t with
      | zero =>
        simp only at h
        split_ifs at h with hok
        exact inv_psim hW L xs _ s' _ (inv_H hW hok hI) h
      | succ t =>
        cases xs with
        | nil => simp at h
        | cons x xs' =>
          simp only at h
          split_ifs at h with hok
          exact inv_psim hW L xs' _ s' _ (inv_X hW hok hI) h
theorem inv_pswaps {W : ℕ} (hW : W ≤ 40) : ∀ (sw : List (ℕ × ℕ)) (s s' : PSt) (S : ℕ),
    GInv W S s → pswaps W sw s = some s' → GInv W (swaps W sw S) s'
  | [], s, s', S, hI, h => by
    simp only [pswaps, Option.some.injEq] at h; subst h; exact hI
  | (p, q) :: L, s, s', S, hI, h => by
    simp only [pswaps] at h
    split_ifs at h with hok
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hok
    exact inv_pswaps hW L _ s' _ (inv_S hW hok.1.1 hok.1.2 hok.2 hI) h
theorem fromDigits_trunc (f : ℕ → ℕ) {m : ℕ} (h : ∀ r, m ≤ r → f r = 0) :
    ∀ W, m ≤ W → fromDigits f W = fromDigits f m
  | 0, hm => by rw [Nat.le_zero.mp hm]
  | W + 1, hm => by
    rcases Nat.eq_or_lt_of_le hm with e | e
    · rw [e]
    · simp only [fromDigits]; rw [h W (by omega), zero_mul, add_zero]
      exact fromDigits_trunc f h W (by omega)
theorem digit_big {W x r : ℕ} (hx : x < 3 ^ W) (hr : W ≤ r) : digit x r = 0 := by
  unfold digit
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hr))]
theorem final_words {prs : List (ℕ × ℕ)} {W k S : ℕ} {s : PSt} (hW : W ≤ 40) (hk : 2 ≤ k)
    (hkW : k ≤ W) (hI : GInv W S s) (hf : finOK prs W k s = true) {w : ℕ}
    (hw : (proj W (k - 1) S).testBit w = true) :
    w < 3 ^ (k - 1) ∧ ∃ col : ℕ → ℕ, (∀ x, col x < 4) ∧
      (∀ pq ∈ prs, pq.1 < pq.2 ∧ col pq.1 ≠ col pq.2) ∧
      ∀ q < k - 1, digit w q + 1 = col q ^^^ col (q + 1) := by
  simp only [finOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hf
  obtain ⟨⟨hlv, hbd⟩, hpr⟩ := hf
  have hc : ∃ c < 3, (gmv1 W (k - 1) c 0 S).testBit w = true := by
    unfold proj at hw
    change (gmv1 W (k - 1) 0 0 S ||| (gmv1 W (k - 1) 1 0 S ||| gmv1 W (k - 1) 2 0 S)).testBit w = true at hw
    rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true] at hw
    rcases hw with h | h | h
    · exact ⟨0, by norm_num, h⟩
    · exact ⟨1, by norm_num, h⟩
    · exact ⟨2, by norm_num, h⟩
  obtain ⟨c, hc3, h⟩ := hc
  obtain ⟨w0, hS, hlt0, -, rfl⟩ := gmv1_spec hW (show k - 1 < W by omega) hc3 h
  obtain ⟨-, col, c4, cE, cS⟩ := hI w0 hS
  set f := Function.update (fun r => digit w0 r) (k - 1) 0 with hfdef
  have hf3 : ∀ r, f r < 3 := upd_lt (fun r => digit_lt w0 r) (by norm_num)
  have hz : ∀ r, k - 1 ≤ r → f r = 0 := by
    intro r hr
    by_cases e : r = k - 1
    · subst e; simp [hfdef]
    · simp only [hfdef, Function.update_of_ne e]
      by_cases hrW : r < W
      · have hl := hlv r hrW
        have : s.lv r = false := by rw [hl]; simp; omega
        exact (cS r hrW).2 this
      · exact digit_big hlt0 (by omega)
  refine ⟨?_, col, c4, ?_, ?_⟩
  · rw [fromDigits_trunc f hz W (by omega)]; exact fromDigits_lt f hf3 _
  · intro pq hpq
    obtain ⟨h1, e, he, h2⟩ := hpr pq hpq
    refine ⟨h1, ?_⟩
    rcases h2 with rfl | rfl
    · exact cE _ he
    · exact Ne.symm (cE _ he)
  · intro q hq
    rw [digit_upd hf3 (by omega)]
    simp only [hfdef, Function.update_of_ne (show q ≠ k - 1 by omega)]
    have hl : s.lv q = true := by rw [hlv q (by omega)]; simp; omega
    have h1 := (cS q (by omega)).1 hl
    have hmod : (q + 1) % k = q + 1 := Nat.mod_eq_of_lt (by omega)
    rcases hbd q (by omega) with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2, hmod] at h1; exact h1
    · rw [e1, e2, hmod, Nat.xor_comm] at h1; exact h1
theorem xstep : ∀ a b c d e : Fin 4, e.val ^^^ (a.val ^^^ c.val ^^^ d.val) = a.val ^^^ b.val →
    e.val = b.val ^^^ c.val ^^^ d.val := by decide
theorem glue_good {C : FCT.Dred.Conf} {W k : ℕ} {ops : List (ℕ × ℕ × ℕ)} {xs : List ℕ}
    {sw : List (ℕ × ℕ)} (hplan : planOK C.pairs W k ops xs sw = true) (hkC : C.k = k)
    (hkF : C.k ≤ C.nF) {v : List ℕ} (hv : RingVec (k - 1) v)
    (hw : (good W k ops sw).testBit (dI v (k - 1)) = true) : C.Good v := by
  obtain ⟨hvl, hv4, hvp, hvp0⟩ := hv
  unfold planOK at hplan
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hplan
  obtain ⟨⟨⟨⟨h3, hW⟩, hk2⟩, hkW⟩, hrest⟩ := hplan
  match xs, hrest with
  | x0 :: x1 :: x2 :: xs', hrest =>
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hrest
    obtain ⟨⟨⟨h01, h02⟩, h12⟩, hrest⟩ := hrest
    split at hrest
    · rename_i s hs
      split at hrest
      · rename_i s' hs'
        have I0 := inv_init hW h3 h01 h02 h12
        have I1 := inv_psim hW ops xs' _ s _ I0 hs
        have I2 := inv_pswaps hW sw s s' _ I1 hs'
        obtain ⟨-, col, c4, cpr, cdig⟩ := final_words hW hk2 hkW I2 hrest hw
        set n := k - 1 with hn
        have g4 := get_lt4 hv4
        set col2 : ℕ → ℕ := fun x => col x ^^^ col 0 ^^^ Dred.get v 0 with hcol2
        have c24 : ∀ x, col2 x < 4 := fun x => xor_lt4 (xor_lt4 (c4 x) (c4 0)) (g4 0)
        have hrel : ∀ i, i < k → col2 i = Dred.get v i := by
          intro i
          induction i with
          | zero => intro _; simp [hcol2]
          | succ i ih =>
            intro hi
            have ih' := ih (by omega)
            have hd := cdig i (by omega)
            rw [digit_dI hv4 hvp (show i < n by omega)] at hd
            have h0 := hvp (i + 1) (by omega) (by omega)
            simp only [Nat.add_sub_cancel] at h0
            have e : Dred.get v (i + 1) ^^^ Dred.get v i = col i ^^^ col (i + 1) := by omega
            rw [← ih'] at e
            simp only [hcol2] at e ⊢
            exact (xstep ⟨col i, c4 i⟩ ⟨col (i + 1), c4 _⟩ ⟨col 0, c4 0⟩ ⟨Dred.get v 0, g4 0⟩
              ⟨Dred.get v (i + 1), g4 _⟩ e).symm
        refine ⟨(List.range C.nF).map col2, by simp, ?_, ?_, ?_⟩
        · intro d hd
          simp only [List.mem_map] at hd
          obtain ⟨x, -, rfl⟩ := hd
          exact c24 x
        · intro i hi
          rw [hvl] at hi
          rw [FCT.Dred.get_map_range _ (by omega)]
          exact hrel i (by omega)
        · intro pq hpq hlt
          simp only [List.length_map, List.length_range] at hlt
          obtain ⟨h1, hne⟩ := cpr pq hpq
          refine ⟨h1, ?_⟩
          rw [FCT.Dred.get_map_range _ (by omega), FCT.Dred.get_map_range _ hlt]
          intro e
          simp only [hcol2] at e
          exact hne (Nat.xor_left_inj.mp (Nat.xor_left_inj.mp e))
      · exact absurd hrest (by simp)
    · exact absurd hrest (by simp)
  | [], hrest => exact absurd hrest (by simp)
  | [_], hrest => exact absurd hrest (by simp)
  | [_, _], hrest => exact absurd hrest (by simp)
end FCT.Bulk
end

-- FCT.Bulk.Assemble
section
namespace FCT.Bulk
open Glue
def Xw (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => Xw w r ^^^ (digit w r + 1)
theorem Xw_lt (w : ℕ) : ∀ r, Xw w r < 4
  | 0 => by simp [Xw]
  | r + 1 => xor_lt4 (Xw_lt w r) (by have := digit_lt w r; omega)
theorem xorPl_step : ∀ X d : Fin 4, d.val < 3 →
    ((X.val = 1 ∧ d.val = 0) ∨ (X.val = 2 ∧ d.val = 1) ∨ (X.val = 3 ∧ d.val = 2) ↔
      X.val ^^^ (d.val + 1) = 0) ∧
    ((X.val = 0 ∧ d.val = 0) ∨ (X.val = 3 ∧ d.val = 1) ∨ (X.val = 2 ∧ d.val = 2) ↔
      X.val ^^^ (d.val + 1) = 1) ∧
    ((X.val = 3 ∧ d.val = 0) ∨ (X.val = 0 ∧ d.val = 1) ∨ (X.val = 1 ∧ d.val = 2) ↔
      X.val ^^^ (d.val + 1) = 2) ∧
    ((X.val = 2 ∧ d.val = 0) ∨ (X.val = 1 ∧ d.val = 1) ∨ (X.val = 0 ∧ d.val = 2) ↔
      X.val ^^^ (d.val + 1) = 3) := by decide
theorem xorPl_spec {n : ℕ} (hn : n ≤ 40) : ∀ r, r ≤ n → ∀ w,
    (xorPl n r).1.testBit w = decide (w < 3 ^ n ∧ Xw w r = 0) ∧
    (xorPl n r).2.1.testBit w = decide (w < 3 ^ n ∧ Xw w r = 1) ∧
    (xorPl n r).2.2.1.testBit w = decide (w < 3 ^ n ∧ Xw w r = 2) ∧
    (xorPl n r).2.2.2.testBit w = decide (w < 3 ^ n ∧ Xw w r = 3)
  | 0, _, w => by simp [xorPl, Xw, testBit_ones]
  | r + 1, hr, w => by
    have ih := xorPl_spec hn r (by omega) w
    rcases h : xorPl n r with ⟨a0, a1, a2, a3⟩
    rw [h] at ih
    obtain ⟨i0, i1, i2, i3⟩ := ih
    simp only [xorPl, h]
    have hq : r < n := by omega
    change (a1 &&& plane n r 0 ||| (a2 &&& plane n r 1 ||| a3 &&& plane n r 2)).testBit w = _ ∧
      (a0 &&& plane n r 0 ||| (a3 &&& plane n r 1 ||| a2 &&& plane n r 2)).testBit w = _ ∧
      (a3 &&& plane n r 0 ||| (a0 &&& plane n r 1 ||| a1 &&& plane n r 2)).testBit w = _ ∧
      (a2 &&& plane n r 0 ||| (a1 &&& plane n r 1 ||| a0 &&& plane n r 2)).testBit w = _
    simp only [Nat.testBit_or, Nat.testBit_and, i0, i1, i2, i3, testBit_plane hn hq (by norm_num : 0 < 3),
      testBit_plane hn hq (by norm_num : 1 < 3), testBit_plane hn hq (by norm_num : 2 < 3), Xw]
    have hs := xorPl_step ⟨Xw w r, Xw_lt w r⟩ ⟨digit w r, by have := digit_lt w r; omega⟩
      (digit_lt w r)
    simp only at hs
    obtain ⟨s0, s1, s2, s3⟩ := hs
    by_cases hw : w < 3 ^ n
    · simp only [hw, true_and]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; exact s0
      · rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; exact s1
      · rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; exact s2
      · rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; exact s3
    · simp [hw]
theorem ringVec_of_proper {n : ℕ} {v : List ℕ} (hl : v.length = n + 1) (h4 : ∀ d ∈ v, d < 4)
    (hp : FCT.Dred.properV (n + 1) v = true) : RingVec n v := by
  simp only [FCT.Dred.properV, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at hp
  refine ⟨hl, h4, fun p h1 h2 => ?_, ?_⟩
  · have := hp p (by omega)
    rw [show (p + (n + 1) - 1) % (n + 1) = p - 1 by
      rw [show p + (n + 1) - 1 = (p - 1) + (n + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]] at this
    rwa [ne_eq, Nat.xor_eq_zero_iff]
  · have := hp 0 (by omega)
    rw [show (0 + (n + 1) - 1) % (n + 1) = n by rw [Nat.mod_eq_of_lt (by omega)]; omega] at this
    rwa [ne_eq, Nat.xor_eq_zero_iff]
theorem xtele : ∀ a b c : Fin 4, b.val ^^^ c.val ^^^ (a.val ^^^ b.val) = a.val ^^^ c.val := by decide
theorem Xw_dI {n : ℕ} {v : List ℕ} (hv : RingVec n v) : ∀ r, r ≤ n →
    Xw (dI v n) r = Dred.get v r ^^^ Dred.get v 0
  | 0, _ => by simp [Xw]
  | r + 1, hr => by
    obtain ⟨hl, h4, hp, hp0⟩ := hv
    simp only [Xw]
    rw [Xw_dI ⟨hl, h4, hp, hp0⟩ r (by omega), digit_dI h4 hp (show r < n by omega)]
    have h0 := hp (r + 1) (by omega) hr
    simp only [Nat.add_sub_cancel] at h0
    rw [show (Dred.get v (r + 1) ^^^ Dred.get v r) - 1 + 1 = Dred.get v (r + 1) ^^^ Dred.get v r by omega]
    exact xtele ⟨_, get_lt4 h4 (r + 1)⟩ ⟨_, get_lt4 h4 r⟩ ⟨_, get_lt4 h4 0⟩
theorem valid_word {n : ℕ} (hn : n ≤ 40) {v : List ℕ} (hv : RingVec n v) :
    (valid n).testBit (dI v n) = true := by
  have hlt : dI v n < 3 ^ n := dI_lt hv.2.1 hv.2.2.1
  unfold valid
  rw [testBit_diff, testBit_ones, (xorPl_spec hn n le_rfl _).1, Xw_dI hv n le_rfl]
  have := hv.2.2.2
  simp only [hlt, decide_true, Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not, not_and,
    true_implies]
  rw [Nat.xor_comm]; exact this
end FCT.Bulk
end

-- FCT.Glue
section
namespace FCT
open Equiv Function
universe u
namespace Map
variable {D : Type u} [DecidableEq D] [Finite D] (M : Map D)
def Inner (K : D → Prop) (z : D) : Prop := K z ∧ K (M.e z)
def Outer (K : D → Prop) (z : D) : Prop := ¬ M.Inner K z
theorem outer_eclosed (hp : M.Plain) (K : D → Prop) : M.EClosed (M.Outer K) := by
  intro z; unfold Outer Inner; rw [(hp z).1]; tauto
def NClosed (K : D → Prop) : Prop := ∀ z, K (M.n z) ↔ K z
theorem f_eq_n_inv_e (hp : M.Plain) (z : D) : M.f z = M.n.symm (M.e z) := by
  apply M.n.injective
  have := M.nfe (M.e z)
  rw [(hp z).1] at this
  rw [this]; simp
theorem nclosed_symm {K : D → Prop} (hK : M.NClosed K) (z : D) : K (M.n.symm z) ↔ K z := by
  rw [← hK]; simp
theorem mem_f_of_inner (hp : M.Plain) {K : D → Prop} (hK : M.NClosed K) {z : D}
    (hz : M.Inner K z) : K (M.f z) := by
  rw [M.f_eq_n_inv_e hp, M.nclosed_symm hK]; exact hz.2
noncomputable def liftCol {P : D → Prop} (κ : {z // P z} → Fin 4) (z : D) : Fin 4 :=
  by classical exact if h : P z then κ ⟨z, h⟩ else 0
theorem liftCol_of {P : D → Prop} (κ : {z // P z} → Fin 4) {z : D} (h : P z) :
    liftCol κ z = κ ⟨z, h⟩ := by
  unfold liftCol; simp [h]
theorem coloring_shrink (hp : M.Plain) {P : D → Prop} (hP : M.EClosed P)
    {κ : {z // P z} → Fin 4} (hκ : (M.shrink P).Coloring κ) {z : D} (hz : P z) :
    liftCol κ (frPerm M.f P z) = liftCol κ z ∧ liftCol κ (M.e z) ≠ liftCol κ z := by
  have h1 := (hκ ⟨z, hz⟩).1
  have h2 := (hκ ⟨z, hz⟩).2
  have ef : (M.shrink P).f ⟨z, hz⟩ = ⟨frPerm M.f P z, (frPerm_mem_iff M.f P z).2 hz⟩ :=
    Subtype.ext (M.shrink_f P _)
  have ee : (M.shrink P).e ⟨z, hz⟩ = ⟨M.e z, (hP z).2 hz⟩ := Subtype.ext (M.shrink_e hp hP _)
  rw [ef] at h1; rw [ee] at h2
  rw [liftCol_of κ hz, liftCol_of κ ((frPerm_mem_iff M.f P z).2 hz), liftCol_of κ ((hP z).2 hz)]
  exact ⟨h1, h2⟩
theorem glue (hp : M.Plain) {K : D → Prop} (hK : M.NClosed K)
    {κO : {z // M.Outer K z} → Fin 4} (hO : (M.shrink (M.Outer K)).Coloring κO)
    (κK : D → Fin 4)
    (hE : ∀ z, M.Inner K z → κK (M.e z) ≠ κK z)
    (hF : ∀ z, M.Inner K z → κK (M.f z) = κK z)
    (hA : ∀ s, K s → ¬ K (M.e s) → liftCol κO s = κK s) :
    M.FourColorable := by
  classical
  have hPc := M.outer_eclosed hp K
  set κ : D → Fin 4 := fun z => if M.Inner K z then κK z else liftCol κO z with hκdef
  have kin : ∀ z, M.Inner K z → κ z = κK z := fun z h => if_pos h
  have kout : ∀ z, ¬ M.Inner K z → κ z = liftCol κO z := fun z h => if_neg h
  have hA' : ∀ s, K s → ¬ M.Inner K s → liftCol κO s = κK s :=
    fun s hs hn => hA s hs (fun h => hn ⟨hs, h⟩)
  refine ⟨κ, fun z => ⟨?_, ?_⟩⟩
  ·
    by_cases hz : M.Inner K z
    · have hfK := M.mem_f_of_inner hp hK hz
      by_cases hfz : M.Inner K (M.f z)
      · rw [kin _ hfz, kin _ hz, hF z hz]
      · rw [kout _ hfz, kin _ hz, hA' _ hfK hfz, hF z hz]
    · by_cases hfz : M.Inner K (M.f z)
      ·
        obtain ⟨j, hj, hjz, hkeep, hI⟩ := isFR_frPerm M.f (M.Outer K) (x := z) hz
        have hc := (M.coloring_shrink hp hPc hO hz).1
        rw [hjz] at hkeep
        rw [kin _ hfz, kout _ hz, ← hc, hjz]
        have walk : ∀ i, 1 ≤ i → i < j → M.Inner K ((⇑M.f)^[i] z) ∧
            κK ((⇑M.f)^[i] z) = κK (M.f z) := by
          intro i h1 h2
          induction i with
          | zero => omega
          | succ i ih =>
            refine ⟨not_not.1 (hI (i + 1) (by omega) h2), ?_⟩
            rcases Nat.eq_zero_or_pos i with rfl | hi
            · rfl
            · obtain ⟨hin, hk⟩ := ih hi (by omega)
              rw [iterate_succ_apply', hF _ hin, hk]
        have hj2 : 2 ≤ j := by
          by_contra h
          have : j = 1 := by omega
          subst this; exact hkeep hfz
        obtain ⟨hin, hk⟩ := walk (j - 1) (by omega) (by omega)
        have e1 : (⇑M.f)^[j] z = M.f ((⇑M.f)^[j - 1] z) := by
          rw [← iterate_succ_apply' (f := M.f), show (j - 1).succ = j by omega]
        rw [e1, hA' _ (M.mem_f_of_inner hp hK hin) (by rw [← e1]; exact hkeep), hF _ hin, hk]
      · rw [kout _ hfz, kout _ hz]
        have := (M.coloring_shrink hp hPc hO hz).1
        rwa [frPerm_eq_of_mem M.f _ hz hfz] at this
  ·
    by_cases hz : M.Inner K z
    · have hez : M.Inner K (M.e z) := ⟨hz.2, by rw [(hp z).1]; exact hz.1⟩
      rw [kin _ hz, kin _ hez]; exact hE z hz
    · have hez : ¬ M.Inner K (M.e z) := fun h =>
        hz ⟨by have := h.2; rwa [(hp z).1] at this, h.1⟩
      rw [kout _ hz, kout _ hez]
      exact (M.coloring_shrink hp hPc hO hz).2
end Map
end FCT
end

-- FCT.Reduce
section
namespace FCT
open Equiv Function FCT.Dred
universe u
namespace Dred.Conf
structure Spec (C : Conf) : Prop where
  nC_lt : ∀ y < C.m, C.nC y < C.m
  ni_lt : ∀ y < C.m, C.ni y < C.m
  n_ni : ∀ y < C.m, C.nC (C.ni y) = y
  eC_lt : ∀ y < C.m, C.eC y < C.m
  ee : ∀ y < C.m, C.eC (C.eC y) = y
  face_f : ∀ y < C.m, C.inner y = true → C.face (C.fC y) = C.face y
  face_lt : ∀ y < C.m, C.face y < C.nF
  cut_ring : ∀ y < C.m, C.inner y = false → ∃ i < C.k, C.ring i = y
  k_le : C.k ≤ C.nF
  k_pos : 0 < C.k
  ring_lt : ∀ i < C.k, C.ring i < C.m
  ring_cut : ∀ i < C.k, C.inner (C.ring i) = false
  ring_face : ∀ i < C.k, C.face (C.ring i) = i
  ring_walk : ∀ i < C.k, C.walk C.m (C.ni (C.ring ((i + 1) % C.k))) = C.ring i
  ring_inj : ∀ i < C.k, ∀ j < C.k, C.ring i = C.ring j → i = j
  ex_inner : ∃ y < C.m, C.inner y = true
theorem spec_of_valid (C : Conf) (h : C.valid = true) : C.Spec := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨hA, hk1⟩, hk2⟩, hR⟩, hI⟩, hE⟩ := h
  refine ⟨fun y hy => (hA y hy).1.1.1.1.1.1.1.1, fun y hy => (hA y hy).1.1.1.1.1.1.1.2,
    fun y hy => (hA y hy).1.1.1.1.1.1.2, fun y hy => (hA y hy).1.1.1.1.2,
    fun y hy => (hA y hy).1.1.1.2, fun y hy h => ?_, fun y hy => (hA y hy).1.2,
    fun y hy h => ?_, hk1, hk2, fun i hi => (hR i hi).1.1.1, fun i hi => (hR i hi).1.1.2,
    fun i hi => (hR i hi).1.2, fun i hi => (hR i hi).2, fun i hi j hj e => ?_, hE⟩
  · rcases (hA y hy).1.1.2 with h' | h'
    · rw [h] at h'; exact absurd h' (by simp)
    · exact h'
  · rcases (hA y hy).2 with h' | h'
    · rw [h] at h'; exact absurd h' (by simp)
    · exact h'
  · rcases hI i hi j hj with h' | h'
    · exact absurd e h'
    · exact h'
def hasInner (C : Conf) : Bool := (List.range C.m).any (fun y => decide (C.k ≤ C.face y))
end Dred.Conf
namespace Map
variable {D : Type u} [DecidableEq D] [Finite D]
def MinBelow (G : Map D) : Prop :=
  ∀ (D' : Type u) [DecidableEq D'] [Finite D'] (M : Map D'), M.Planar → M.Plain →
    M.Bridgeless → orbits M.f < orbits G.f → M.FourColorable
structure Occ (C : Conf) (G : Map D) where
  φ : ℕ → D
  inj : ∀ y < C.m, ∀ y' < C.m, φ y = φ y' → y = y'
  hn : ∀ y < C.m, G.n (φ y) = φ (C.nC y)
  he : ∀ y < C.m, C.inner y = true → G.e (φ y) = φ (C.eC y)
def Occ.K {C : Conf} {G : Map D} (o : Occ C G) : D → Prop :=
  fun z => ∃ y, y < C.m ∧ C.inner y = true ∧ o.φ y = z
theorem glue_gen (M : Map D) (hp : M.Plain) {K I : D → Prop}
    (hIf : ∀ z, M.Inner I z → K (M.f z))
    {κO : {z // M.Outer I z} → Fin 4} (hO : (M.shrink (M.Outer I)).Coloring κO)
    (κK : D → Fin 4)
    (hE : ∀ z, M.Inner I z → κK (M.e z) ≠ κK z)
    (hF : ∀ z, M.Inner I z → κK (M.f z) = κK z)
    (hA' : ∀ s, K s → ¬ M.Inner I s → liftCol κO s = κK s) :
    M.FourColorable := by
  classical
  have hPc := M.outer_eclosed hp I
  set κ : D → Fin 4 := fun z => if M.Inner I z then κK z else liftCol κO z with hκdef
  have kin : ∀ z, M.Inner I z → κ z = κK z := fun z h => if_pos h
  have kout : ∀ z, ¬ M.Inner I z → κ z = liftCol κO z := fun z h => if_neg h
  refine ⟨κ, fun z => ⟨?_, ?_⟩⟩
  · by_cases hz : M.Inner I z
    · have hfK := hIf z hz
      by_cases hfz : M.Inner I (M.f z)
      · rw [kin _ hfz, kin _ hz, hF z hz]
      · rw [kout _ hfz, kin _ hz, hA' _ hfK hfz, hF z hz]
    · by_cases hfz : M.Inner I (M.f z)
      · obtain ⟨j, hj, hjz, hkeep, hI⟩ := isFR_frPerm M.f (M.Outer I) (x := z) hz
        have hc := (M.coloring_shrink hp hPc hO hz).1
        rw [hjz] at hkeep
        rw [kin _ hfz, kout _ hz, ← hc, hjz]
        have walk : ∀ i, 1 ≤ i → i < j → M.Inner I ((⇑M.f)^[i] z) ∧
            κK ((⇑M.f)^[i] z) = κK (M.f z) := by
          intro i h1 h2
          induction i with
          | zero => omega
          | succ i ih =>
            refine ⟨not_not.1 (hI (i + 1) (by omega) h2), ?_⟩
            rcases Nat.eq_zero_or_pos i with rfl | hi
            · rfl
            · obtain ⟨hin, hk⟩ := ih hi (by omega)
              rw [iterate_succ_apply', hF _ hin, hk]
        have hj2 : 2 ≤ j := by
          by_contra h
          have : j = 1 := by omega
          subst this; exact hkeep hfz
        obtain ⟨hin, hk⟩ := walk (j - 1) (by omega) (by omega)
        have e1 : (⇑M.f)^[j] z = M.f ((⇑M.f)^[j - 1] z) := by
          rw [← iterate_succ_apply' (f := M.f), show (j - 1).succ = j by omega]
        rw [e1, hA' _ (hIf _ hin) (by rw [← e1]; exact hkeep), hF _ hin, hk]
      · rw [kout _ hfz, kout _ hz]
        have := (M.coloring_shrink hp hPc hO hz).1
        rwa [frPerm_eq_of_mem M.f _ hz hfz] at this
  · by_cases hz : M.Inner I z
    · have hez : M.Inner I (M.e z) := ⟨hz.2, by rw [(hp z).1]; exact hz.1⟩
      rw [kin _ hz, kin _ hez]; exact hE z hz
    · have hez : ¬ M.Inner I (M.e z) := fun h =>
        hz ⟨by have := h.2; rwa [(hp z).1] at this, h.1⟩
      rw [kout _ hz, kout _ hez]
      exact (M.coloring_shrink hp hPc hO hz).2
noncomputable def Occ.vecL {C : Conf} {G : Map D} (o : Occ C G)
    (κ : {z // G.Outer o.K z} → Fin 4) : List ℕ :=
  (List.range C.k).map (fun i => (liftCol κ (o.φ (C.ring i))).val)
theorem reduce_of (G : Map D) (C : Conf) (hv : C.valid = true) (hP : G.Planar)
    (hp : G.Plain) (o : Occ C G)
    (hgood : ∀ Λ : List ℕ → Prop, RingSet C.k Λ →
      (∀ κ, (G.shrink (G.Outer o.K)).Coloring κ → Λ (o.vecL κ)) → ∃ v, Λ v ∧ C.Good v) :
    G.FourColorable := by
  classical
  have S := C.spec_of_valid hv
  set φ := o.φ
  set K : D → Prop := fun z => ∃ y, y < C.m ∧ φ y = z with hKdef
  have phi_ni : ∀ y < C.m, G.n.symm (φ y) = φ (C.ni y) := by
    intro y hy
    apply G.n.injective; simp only [Equiv.apply_symm_apply]
    rw [o.hn _ (S.ni_lt y hy), S.n_ni y hy]
  have hK : G.NClosed K := by
    intro z
    constructor
    · rintro ⟨y, hy, hyz⟩
      refine ⟨C.ni y, S.ni_lt y hy, ?_⟩
      rw [← phi_ni y hy, hyz]; simp
    · rintro ⟨y, hy, rfl⟩
      exact ⟨C.nC y, S.nC_lt y hy, (o.hn y hy).symm⟩
  set I := o.K with hIdef
  have inner_e : ∀ y < C.m, C.inner y = true → C.inner (C.eC y) = true := by
    intro y hy h
    simp only [Conf.inner, bne_iff_ne, ne_eq] at h ⊢
    rw [S.ee y hy]; exact fun e => h e.symm
  have inner_iff : ∀ y < C.m, G.Inner I (φ y) ↔ C.inner y = true := by
    intro y hy
    constructor
    · rintro ⟨⟨y', hy', hin', e⟩, -⟩
      rwa [o.inj _ hy' _ hy e] at hin'
    · intro h
      exact ⟨⟨y, hy, h, rfl⟩, ⟨C.eC y, S.eC_lt y hy, inner_e y hy h, (o.he y hy h).symm⟩⟩
  have inner_of : ∀ z, G.Inner I z → ∃ y < C.m, C.inner y = true ∧ φ y = z := by
    rintro z ⟨⟨y, hy, hin, rfl⟩, -⟩; exact ⟨y, hy, hin, rfl⟩
  have f_phi : ∀ y < C.m, C.inner y = true → G.f (φ y) = φ (C.fC y) := by
    intro y hy h
    rw [G.f_eq_n_inv_e hp, o.he y hy h, phi_ni _ (S.eC_lt y hy)]; rfl
  have fC_lt : ∀ y < C.m, C.fC y < C.m := fun y hy => S.ni_lt _ (S.eC_lt y hy)
  set P := G.Outer I with hPdef
  have hPe := G.outer_eclosed hp I
  set O := G.shrink P
  set k := C.k
  have hk := S.k_pos
  have ringP : ∀ i < k, P (φ (C.ring i)) := fun i hi h =>
    absurd ((inner_iff _ (S.ring_lt i hi)).1 h) (by rw [S.ring_cut i hi]; simp)
  let r : ℕ → {z // P z} := fun i =>
    ⟨φ (C.ring (i % k)), ringP _ (Nat.mod_lt _ hk)⟩
  have ringStep : ∀ i, O.n (r i) = r (i + 1) := by
    intro i
    set t := (i + 1) % k
    have ht : t < k := Nat.mod_lt _ hk
    have hi : i % k < k := Nat.mod_lt _ hk
    have htt : (i % k + 1) % k = t := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    set x := φ (C.ring t)
    have hxP : P x := ringP t ht
    have hwalk := S.ring_walk (i % k) hi
    rw [htt] at hwalk
    have hcut := S.ring_cut (i % k) hi
    rw [← hwalk] at hcut
    obtain ⟨j, hj, hI⟩ := C.walk_spec _ _ hcut
    rw [hwalk] at hj
    set w := C.ni (C.ring t)
    have hw : w < C.m := S.ni_lt _ (S.ring_lt t ht)
    have iter_lt : ∀ i' ≤ j, C.fC^[i'] w < C.m := by
      intro i' _
      induction i' with
      | zero => exact hw
      | succ i' ih => rw [iterate_succ_apply']; exact fC_lt _ (ih (by omega))
    have fwalk : ∀ i' ≤ j, (⇑G.f)^[i' + 1] (G.e x) = φ (C.fC^[i'] w) := by
      intro i' hi'
      induction i' with
      | zero =>
        show G.f (G.e x) = φ w
        rw [f_e_eq, phi_ni _ (S.ring_lt t ht)]
      | succ i' ih =>
        rw [iterate_succ_apply', ih (by omega), f_phi _ (iter_lt i' (by omega))
          (hI i' (by omega)), ← iterate_succ_apply' C.fC]
    have hfr : frPerm G.f P (G.e x) = φ (C.ring (i % k)) := by
      have heP : P (G.e x) := (hPe x).2 hxP
      apply frPerm_eq G.f P heP
      refine ⟨j + 1, by omega, by rw [fwalk j le_rfl, hj], ringP _ hi, fun i' h1 h2 => ?_⟩
      obtain ⟨i'', rfl⟩ : ∃ i'', i' = i'' + 1 := ⟨i' - 1, by omega⟩
      rw [fwalk i'' (by omega)]
      intro h
      exact h ((inner_iff _ (iter_lt i'' (by omega))).2 (hI i'' (by omega)))
    have e1 : O.e (r (i + 1)) = ⟨G.e x, (hPe x).2 hxP⟩ := Subtype.ext (G.shrink_e hp hPe _)
    have e2 : O.f ⟨G.e x, (hPe x).2 hxP⟩ = r i := Subtype.ext (by
      rw [G.shrink_f]; exact hfr)
    have := O.nfe (r (i + 1))
    rw [e1, e2] at this
    exact this
  have rd_eq : ∀ i, O.rd (r 0) i = r i := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [show O.rd (r 0) (i + 1) = O.n (O.rd (r 0) i) from iterate_succ_apply' _ _ _, ih,
        ringStep]
  have r_inj : ∀ i < k, ∀ j < k, r i = r j → i = j := by
    intro i hi j hj e
    have e' := congrArg Subtype.val e
    simp only [r, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at e'
    exact S.ring_inj i hi j hj (o.inj _ (S.ring_lt i hi) _ (S.ring_lt j hj) e')
  have hper : minimalPeriod O.n (r 0) = k := by
    have hpt : IsPeriodicPt O.n k (r 0) := by
      show (⇑O.n)^[k] (r 0) = r 0
      rw [show (⇑O.n)^[k] (r 0) = O.rd (r 0) k from rfl, rd_eq]
      simp [r, Nat.mod_self]
    have h1 := hpt.minimalPeriod_le hk
    have h2 := minimalPeriod_pos_of_mem_periodicPts ⟨k, hk, hpt⟩
    have h3 := iterate_minimalPeriod (f := O.n) (x := r 0)
    rw [show (⇑O.n)^[minimalPeriod O.n (r 0)] (r 0) = O.rd (r 0) (minimalPeriod O.n (r 0))
      from rfl, rd_eq] at h3
    by_contra hne
    have := r_inj _ (by omega) 0 hk h3
    omega
  set vec := O.nodeVec (r 0) k with hvec
  have hR : RingSet k (O.nodeSet (r 0) k) := nodeSet_ring (G.planar_shrink hp hPe hP) (G.plain_shrink hp hPe) hk hper
  have vec_eq : ∀ κ, vec κ = o.vecL κ := by
    intro κ
    apply List.ext_getElem
    · simp [vec, nodeVec, Occ.vecL, k]
    · intro i h1 h2
      have hi : i < k := by simpa [vec, nodeVec] using h1
      simp only [vec, nodeVec, Occ.vecL, List.getElem_map, List.getElem_range]
      rw [rd_eq]
      have hr : r i = ⟨φ (C.ring i), ringP i hi⟩ := Subtype.ext (by simp [r, Nat.mod_eq_of_lt hi])
      rw [hr]
      unfold liftCol
      split_ifs with h
      · rfl
      · exact absurd (ringP i hi) h
  have hgood : ∃ κ, O.Coloring κ ∧ C.Good (vec κ) := by
    obtain ⟨v, ⟨κ, hκ, rfl⟩, hgv⟩ := hgood _ hR fun κ hκ => ⟨κ, hκ, (vec_eq κ).symm⟩
    exact ⟨κ, hκ, hgv⟩
  obtain ⟨κ, hκ, hgv⟩ := hgood
  have h4 := hR.proper _ ⟨κ, hκ, rfl⟩
  obtain ⟨col, hcl, hc4, hcv, hPOK⟩ := hgv
  let ψ : D → ℕ := fun z => if h : K z then Classical.choose h else 0
  have hψ : ∀ y < C.m, ψ (φ y) = y := by
    intro y hy
    have h : K (φ y) := ⟨y, hy, rfl⟩
    simp only [ψ, dif_pos h]
    have := Classical.choose_spec h
    exact o.inj _ this.1 _ hy this.2
  let κK : D → Fin 4 := fun z => ⟨Dred.get col (C.face (ψ z)) % 4, Nat.mod_lt _ (by omega)⟩
  have col4 : ∀ q, Dred.get col q < 4 := by
    intro q
    simp only [Dred.get, List.getD_eq_getElem?_getD]
    cases h : col[q]? with
    | none => simp
    | some d => exact hc4 d (List.mem_of_getElem? h)
  have κK_phi : ∀ y < C.m, (κK (φ y)).val = Dred.get col (C.face y) := by
    intro y hy; simp only [κK, hψ y hy]; exact Nat.mod_eq_of_lt (col4 _)
  have pair_ne : ∀ y < C.m, C.inner y = true → Dred.get col (C.face y) ≠ Dred.get col (C.face (C.eC y)) := by
    intro y hy hin
    have hmem : (min (C.face y) (C.face (C.eC y)), max (C.face y) (C.face (C.eC y))) ∈ C.pairs := by
      simp only [Conf.pairs, List.mem_map, List.mem_filter, List.mem_range]
      exact ⟨y, ⟨hy, hin⟩, rfl⟩
    have hlt : max (C.face y) (C.face (C.eC y)) < col.length := by
      rw [hcl]; exact max_lt (S.face_lt y hy) (S.face_lt _ (S.eC_lt y hy))
    obtain ⟨-, hne⟩ := hPOK _ hmem hlt
    simp only at hne
    rcases le_total (C.face y) (C.face (C.eC y)) with h | h
    · rwa [min_eq_left h, max_eq_right h] at hne
    · rw [min_eq_right h, max_eq_left h] at hne; exact Ne.symm hne
  refine G.glue_gen hp (K := K) (fun z hz => ?_) hκ κK ?_ ?_ ?_
  · obtain ⟨y, hy, hin, rfl⟩ := inner_of z hz
    rw [f_phi y hy hin]; exact ⟨_, fC_lt y hy, rfl⟩
  · intro z hz
    obtain ⟨y, hy, hin, rfl⟩ := inner_of z hz
    rw [o.he y hy hin]
    intro e
    apply pair_ne y hy hin
    rw [← κK_phi y hy, ← κK_phi _ (S.eC_lt y hy), e]
  · intro z hz
    obtain ⟨y, hy, hin, rfl⟩ := inner_of z hz
    rw [f_phi y hy hin]
    apply Fin.ext
    rw [κK_phi _ (fC_lt y hy), κK_phi y hy, S.face_f y hy hin]
  · rintro s ⟨y, hy, rfl⟩ hes
    have hcut : C.inner y = false := by
      by_contra h
      exact hes ((inner_iff y hy).2 (by simpa using h))
    obtain ⟨i, hi, rfl⟩ := S.cut_ring y hy hcut
    rw [liftCol_of κ (ringP i hi)]
    have hr : (⟨φ (C.ring i), ringP i hi⟩ : {z // P z}) = O.rd (r 0) i := by
      rw [rd_eq]; apply Subtype.ext
      show φ (C.ring i) = φ (C.ring (i % k)); rw [Nat.mod_eq_of_lt (show i < k from hi)]
    rw [hr]
    apply Fin.ext
    rw [κK_phi _ hy, S.ring_face i hi, hcv i (by rw [h4.1]; exact hi), get_nodeVec _ hi]
theorem _root_.FCT.Dred.Conf.hasInner_spec {C : Conf} (h : C.hasInner = true) :
    ∃ y < C.m, C.k ≤ C.face y := by
  simpa [Conf.hasInner] using h
theorem Occ.inner_face {C : Conf} {G : Map D} (o : Occ C G) (hv : C.valid = true) (hp : G.Plain)
    {y : ℕ} (hy : y < C.m) (hk : C.k ≤ C.face y) :
    ∀ i, G.Inner o.K ((⇑G.f)^[i] (o.φ y)) := by
  have S := C.spec_of_valid hv
  have phi_ni : ∀ y < C.m, G.n.symm (o.φ y) = o.φ (C.ni y) := by
    intro y hy
    apply G.n.injective; simp only [Equiv.apply_symm_apply]
    rw [o.hn _ (S.ni_lt y hy), S.n_ni y hy]
  have inn : ∀ w < C.m, C.k ≤ C.face w → C.inner w = true := by
    intro w hw hkw
    by_contra hc
    obtain ⟨i, hi, hiw⟩ := S.cut_ring w hw (by simpa using hc)
    have := S.ring_face i hi; rw [hiw] at this; omega
  have step : ∀ i, C.fC^[i] y < C.m ∧ C.face (C.fC^[i] y) = C.face y ∧
      (⇑G.f)^[i] (o.φ y) = o.φ (C.fC^[i] y) := by
    intro i
    induction i with
    | zero => exact ⟨hy, rfl, rfl⟩
    | succ i ih =>
      obtain ⟨hl, hf, he⟩ := ih
      have hin := inn _ hl (hf ▸ hk)
      refine ⟨?_, ?_, ?_⟩
      · rw [iterate_succ_apply']; exact S.ni_lt _ (S.eC_lt _ hl)
      · rw [iterate_succ_apply', S.face_f _ hl hin, hf]
      · rw [iterate_succ_apply', iterate_succ_apply', he, G.f_eq_n_inv_e hp, o.he _ hl hin,
          phi_ni _ (S.eC_lt _ hl)]; rfl
  intro i
  obtain ⟨hl, hf, he⟩ := step i
  have hin := inn _ hl (hf ▸ hk)
  rw [he]
  have hin' : C.inner (C.eC (C.fC^[i] y)) = true := by
    simp only [Conf.inner, bne_iff_ne, ne_eq] at hin ⊢
    rw [S.ee _ hl]; exact fun e => hin e.symm
  exact ⟨⟨_, hl, hin, rfl⟩, ⟨C.eC _, S.eC_lt _ hl, hin', (o.he _ hl hin).symm⟩⟩
theorem reduce (G : Map D) (C : Conf) (hv : C.valid = true) (hd : DRedX C) (hP : G.Planar)
    (hp : G.Plain) (hb : G.Bridgeless)
    (hmin : G.MinBelow) (o : Occ C G) (hf : C.hasInner = true := by decide +kernel) :
    G.FourColorable := by
  classical
  have S := C.spec_of_valid hv
  have hPe := G.outer_eclosed hp o.K
  obtain ⟨y1, hy1, hk1⟩ := C.hasInner_spec hf
  have hOcard : orbits (G.shrink (G.Outer o.K)).f < orbits G.f :=
    G.faces_shrink_lt _ (z := o.φ y1) (fun i h => h (o.inner_face hv hp hy1 hk1 i))
  obtain ⟨κO, hκO⟩ := hmin _ _ (G.planar_shrink hp hPe hP) (G.plain_shrink hp hPe)
    (G.bridgeless_shrink hp hPe hb) hOcard
  apply reduce_of G C hv hP hp o
  intro Λ hR hall
  by_contra hno
  push Not at hno
  exact hd Λ hR (fun v hv h => hno v hv h) _ (hall κO hκO)
end Map
end FCT
end

-- FCT.StepNF
section
namespace FCT
open Equiv Function Relation
universe u
namespace Map
variable {D : Type u} [Finite D] [DecidableEq D] (M : Map D) (a b : D)
theorem defect_add : M.defect + (orbits M.e + orbits M.n + orbits M.f) =
    Nat.card D + 2 * M.components := by
  have := M.euler_le; unfold defect; omega
theorem stepNF_e : (M.stepNF a b).e = M.e := rfl
theorem stepNF_n : (M.stepNF a b).n = M.n * swap a b := rfl
theorem stepNF_f : (M.stepNF a b).f = swap a b * M.f := rfl
theorem stepNF_stepNF : (M.stepNF a b).stepNF a b = M := by
  cases M; simp [stepNF, mul_assoc, Equiv.swap_mul_self_mul]
theorem conn_iff_link (N : Map D) (x y : D) : N.Conn x y ↔ EqvGen (linkRel N.n N.f N.e) x y := by
  unfold Conn Link; rw [show (fun x y => y = N.e x ∨ y = N.n x ∨ y = N.f x) = linkRel N.e N.n N.f
    from rfl, linkRel_rot]
theorem comp_stepNF_eq (h1 : M.Conn a b) (h2 : (M.stepNF a b).Conn a b) :
    (M.stepNF a b).components = M.components := by
  have c := step_counts a b M.n M.f M.e ((conn_iff_link M a b).1 h1)
  have c3 := c.2.2 ((conn_iff_link _ a b).1 h2)
  rw [components_eq, components_eq, ncomp_rot M.e, ncomp_rot (M.stepNF a b).e]
  exact c3
theorem comp_stepNF_le (h1 : M.Conn a b) :
    M.components ≤ (M.stepNF a b).components ∧
    (M.stepNF a b).components ≤ M.components + 1 := by
  have c := step_counts a b M.n M.f M.e ((conn_iff_link M a b).1 h1)
  rw [components_eq, components_eq, ncomp_rot M.e, ncomp_rot (M.stepNF a b).e]
  exact ⟨c.1, c.2.1⟩
theorem comp_stepNF_join (h : ¬ M.Conn a b) :
    (M.stepNF a b).components + 1 = M.components := by
  have hn : ¬ M.n.SameCycle a b := fun h' => h (M.conn_of_sameCycle_n h')
  have h2 : (M.stepNF a b).Conn a b :=
    (M.stepNF a b).conn_of_sameCycle_n (sameCycle_swapR_of_not M.n a b hn)
  set N := M.stepNF a b
  have e1 : linkSetoid N.n N.f N.e = joinSetoid (linkSetoid (N.n * swap a b) (swap a b * N.f) N.e) a b := by
    ext x y; exact link_iff_join N.n N.f N.e a b ((conn_iff_link N a b).1 h2) x y
  have hNN : N.stepNF a b = M := stepNF_stepNF M a b
  have e2 : linkSetoid (N.n * swap a b) (swap a b * N.f) N.e = linkSetoid M.n M.f M.e := by
    rw [← hNN]; rfl
  rw [e2] at e1
  have hnot : ¬ (linkSetoid M.n M.f M.e) a b := fun h' => h ((conn_iff_link M a b).2 h')
  have := card_joinSetoid (linkSetoid M.n M.f M.e) a b hnot
  rw [components_eq, components_eq, ncomp_rot M.e, ncomp_rot N.e]
  unfold ncomp; rw [e1]; exact this
theorem defect_stepNF_mm_join (hn : ¬ M.n.SameCycle a b) (hf : ¬ M.f.SameCycle a b)
    (hc : ¬ M.Conn a b) : (M.stepNF a b).defect = M.defect := by
  have h1 := ncyc_swapR_merge M.n a b hn
  have h2 := ncyc_swapL_merge M.f a b hf
  have hcc := comp_stepNF_join M a b hc
  have d1 := M.defect_add; have d2 := (M.stepNF a b).defect_add
  rw [stepNF_e, stepNF_n, stepNF_f] at d2
  simp only [orbits_eq] at d1 d2
  unfold swapR at h1
  omega
theorem defect_stepNF_ms (hab : a ≠ b) (hn : ¬ M.n.SameCycle a b) (hf : M.f.SameCycle a b) :
    (M.stepNF a b).defect = M.defect := by
  have h1 := ncyc_swapR_merge M.n a b hn
  have h2 := ncyc_swapL_split M.f a b hab hf
  have hc1 : M.Conn a b := M.conn_of_sameCycle_f hf
  have hc2 : (M.stepNF a b).Conn a b :=
    (M.stepNF a b).conn_of_sameCycle_n (sameCycle_swapR_of_not M.n a b hn)
  have hcc := comp_stepNF_eq M a b hc1 hc2
  have d1 := M.defect_add; have d2 := (M.stepNF a b).defect_add
  rw [stepNF_e, stepNF_n, stepNF_f] at d2
  simp only [orbits_eq] at d1 d2
  unfold swapR at h1
  omega
theorem defect_stepNF_mm_conn (hn : ¬ M.n.SameCycle a b) (hf : ¬ M.f.SameCycle a b)
    (hc : M.Conn a b) : (M.stepNF a b).defect = M.defect + 2 := by
  have h1 := ncyc_swapR_merge M.n a b hn
  have h2 := ncyc_swapL_merge M.f a b hf
  have hc2 : (M.stepNF a b).Conn a b :=
    (M.stepNF a b).conn_of_sameCycle_n (sameCycle_swapR_of_not M.n a b hn)
  have hcc := comp_stepNF_eq M a b hc hc2
  have d1 := M.defect_add; have d2 := (M.stepNF a b).defect_add
  rw [stepNF_e, stepNF_n, stepNF_f] at d2
  simp only [orbits_eq] at d1 d2
  unfold swapR at h1
  omega
theorem defect_stepNF_ss (hab : a ≠ b) (hn : M.n.SameCycle a b) (hf : M.f.SameCycle a b)
    (hc : (M.stepNF a b).Conn a b) : (M.stepNF a b).defect + 2 = M.defect := by
  have h1 := ncyc_swapR_split M.n a b hab hn
  have h2 := ncyc_swapL_split M.f a b hab hf
  have hcc := comp_stepNF_eq M a b (M.conn_of_sameCycle_f hf) hc
  have d1 := M.defect_add; have d2 := (M.stepNF a b).defect_add
  rw [stepNF_e, stepNF_n, stepNF_f] at d2
  simp only [orbits_eq] at d1 d2
  unfold swapR at h1
  omega
end Map
end FCT
end

-- FCT.Iso
section
namespace FCT
open Equiv Function Relation
universe u v
theorem sameCycle_congr {α : Type u} {β : Type v} [Finite α] [Finite β] (φ : α ≃ β)
    (σ : Perm α) (τ : Perm β) (h : ∀ x, φ (σ x) = τ (φ x)) (x y : α) :
    σ.SameCycle x y ↔ τ.SameCycle (φ x) (φ y) := by
  constructor
  · intro hs
    exact sameCycle_rec σ (R := fun x y => τ.SameCycle (φ x) (φ y))
      ⟨fun _ => Perm.SameCycle.refl _ _, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
      (fun z => ⟨1, by simp [h]⟩) hs
  · intro hs
    have h' : ∀ u, φ.symm (τ u) = σ (φ.symm u) := by
      intro u; apply φ.injective; rw [h]; simp
    have := sameCycle_rec τ (R := fun u w => σ.SameCycle (φ.symm u) (φ.symm w))
      ⟨fun _ => Perm.SameCycle.refl _ _, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
      (fun z => ⟨1, by simp [h']⟩) hs
    simpa using this
theorem ncyc_congr {α : Type u} {β : Type v} [Finite α] [Finite β] (φ : α ≃ β)
    (σ : Perm α) (τ : Perm β) (h : ∀ x, φ (σ x) = τ (φ x)) : ncyc σ = ncyc τ := by
  unfold ncyc
  exact Nat.card_congr (Quotient.congr φ (fun x y => sameCycle_congr φ σ τ h x y))
theorem ncomp_congr {α : Type u} {β : Type v} (φ : α ≃ β)
    (e n f : Perm α) (e' n' f' : Perm β) (he : ∀ x, φ (e x) = e' (φ x))
    (hn : ∀ x, φ (n x) = n' (φ x)) (hf : ∀ x, φ (f x) = f' (φ x)) :
    ncomp e n f = ncomp e' n' f' := by
  unfold ncomp
  refine Nat.card_congr (Quotient.congr φ (fun x y => ?_))
  show EqvGen (linkRel e n f) x y ↔ EqvGen (linkRel e' n' f') (φ x) (φ y)
  constructor
  · intro hxy
    exact eqvGen_le (S := fun x y => EqvGen (linkRel e' n' f') (φ x) (φ y))
      ⟨fun _ => EqvGen.refl _, fun h => EqvGen.symm _ _ h, fun h1 h2 => EqvGen.trans _ _ _ h1 h2⟩
      (by rintro x y (rfl | rfl | rfl)
          · exact EqvGen.rel _ _ (Or.inl (he x))
          · exact EqvGen.rel _ _ (Or.inr (Or.inl (hn x)))
          · exact EqvGen.rel _ _ (Or.inr (Or.inr (hf x)))) hxy
  · intro hxy
    have key : ∀ u w, EqvGen (linkRel e' n' f') u w → EqvGen (linkRel e n f) (φ.symm u) (φ.symm w) := by
      intro u w huw
      refine eqvGen_le (S := fun u w => EqvGen (linkRel e n f) (φ.symm u) (φ.symm w))
        ⟨fun _ => EqvGen.refl _, fun h => EqvGen.symm _ _ h, fun h1 h2 => EqvGen.trans _ _ _ h1 h2⟩
        ?_ huw
      rintro u w (rfl | rfl | rfl)
      · refine EqvGen.rel _ _ (Or.inl ?_); apply φ.injective; rw [he]; simp
      · refine EqvGen.rel _ _ (Or.inr (Or.inl ?_)); apply φ.injective; rw [hn]; simp
      · refine EqvGen.rel _ _ (Or.inr (Or.inr ?_)); apply φ.injective; rw [hf]; simp
    simpa using key _ _ hxy
namespace Map
theorem defect_congr {D : Type u} {D' : Type v} [Finite D] [Finite D'] (φ : D ≃ D')
    (M : Map D) (M' : Map D') (he : ∀ x, φ (M.e x) = M'.e (φ x))
    (hn : ∀ x, φ (M.n x) = M'.n (φ x)) (hf : ∀ x, φ (M.f x) = M'.f (φ x)) :
    M.defect = M'.defect := by
  unfold defect
  rw [Nat.card_congr φ, components_eq, components_eq, ncomp_congr φ _ _ _ _ _ _ he hn hf,
    orbits_eq, orbits_eq, orbits_eq, orbits_eq, orbits_eq, orbits_eq,
    ncyc_congr φ _ _ he, ncyc_congr φ _ _ hn, ncyc_congr φ _ _ hf]
end Map
end FCT
end

-- FCT.AddEdge
section
namespace FCT
open Equiv Function Relation
universe u
section Detour
variable {D : Type u} [Finite D] [DecidableEq D] (σ : Perm D) (τ : Perm (D ⊕ Bool))
structure Detour : Prop where
  step : ∀ x, ∃ j, 0 < j ∧ (⇑τ)^[j] (.inl x) = .inl (σ x) ∧
    ∀ i, 0 < i → i < j → ((⇑τ)^[i] (.inl x)).isLeft = false
  back : ∀ r, ∃ j, ((⇑τ)^[j] (.inr r)).isLeft = true
variable {σ τ}
theorem sameCycle_of_step (hs : ∀ x, ∃ j, (⇑τ)^[j] (.inl x) = .inl (σ x)) {x y : D}
    (h : σ.SameCycle x y) : τ.SameCycle (.inl x) (.inl y) :=
  sameCycle_rec σ (R := fun x y => τ.SameCycle (.inl x) (.inl y))
    ⟨fun _ => Perm.SameCycle.refl _ _, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
    (by intro z; obtain ⟨j, hj⟩ := hs z; rw [← hj]; exact sameCycle_iter τ j _) h
theorem Detour.hit (h : Detour σ τ) (u : D ⊕ Bool) : ∃ j, ((⇑τ)^[j] u).isLeft = true := by
  rcases u with x | r
  · exact ⟨0, rfl⟩
  · exact h.back r
open Classical in
noncomputable def Detour.proj (h : Detour σ τ) (u : D ⊕ Bool) : D :=
  ((⇑τ)^[Nat.find (h.hit u)] u).getLeft (Nat.find_spec (h.hit u))
theorem Detour.proj_spec (h : Detour σ τ) (u : D ⊕ Bool) :
    (⇑τ)^[Nat.find (h.hit u)] u = .inl (h.proj u) := by
  classical
  unfold Detour.proj
  exact (Sum.inl_getLeft _ _).symm
theorem Detour.proj_inl (h : Detour σ τ) (x : D) : h.proj (.inl x) = x := by
  classical
  have h0 : Nat.find (h.hit (.inl x)) = 0 := (Nat.find_eq_zero _).2 rfl
  have := h.proj_spec (.inl x)
  rw [h0] at this
  simpa using this.symm
theorem Detour.proj_right (h : Detour σ τ) {u : D ⊕ Bool} (hu : u.isLeft = false) :
    h.proj (τ u) = h.proj u := by
  classical
  have hpos : Nat.find (h.hit u) ≠ 0 := by
    intro h0; have := Nat.find_spec (h.hit u); rw [h0, Function.iterate_zero_apply] at this
    rw [this] at hu; exact Bool.noConfusion hu
  obtain ⟨m, hm⟩ : ∃ m, Nat.find (h.hit u) = m + 1 := ⟨_, (Nat.succ_pred_eq_of_ne_zero hpos).symm⟩
  have hfind : Nat.find (h.hit (τ u)) = m := by
    rw [Nat.find_eq_iff]
    constructor
    · have := Nat.find_spec (h.hit u); rw [hm, iterate_succ_apply] at this; exact this
    · intro n hn hl
      have := Nat.find_min (h.hit u) (show n + 1 < Nat.find (h.hit u) by omega)
      rw [iterate_succ_apply] at this; exact this hl
  have e1 := h.proj_spec (τ u)
  have e2 := h.proj_spec u
  rw [hfind] at e1; rw [hm, iterate_succ_apply, e1] at e2
  exact Sum.inl_injective e2
theorem Detour.proj_step (h : Detour σ τ) (x : D) : h.proj (τ (.inl x)) = σ x := by
  classical
  obtain ⟨j, hj, hjx, hI⟩ := h.step x
  have walk : ∀ k i, j - i = k → 1 ≤ i → i ≤ j → h.proj ((⇑τ)^[i] (.inl x)) = σ x := by
    intro k
    induction k with
    | zero =>
      intro i hk h1 h2
      have : i = j := by omega
      subst this; rw [hjx, h.proj_inl]
    | succ k ih =>
      intro i hk h1 h2
      have hi : i < j := by omega
      have hr := hI i (by omega) hi
      rw [← h.proj_right hr, ← iterate_succ_apply' (f := τ)]
      exact ih (i + 1) (by omega) (by omega) (by omega)
  have := walk (j - 1) 1 rfl le_rfl hj
  simpa using this
theorem Detour.reach (h : Detour σ τ) (u : D ⊕ Bool) : τ.SameCycle u (.inl (h.proj u)) := by
  rw [← h.proj_spec u]; exact sameCycle_iter τ _ u
theorem Detour.sameCycle_iff (h : Detour σ τ) (x y : D) :
    τ.SameCycle (.inl x) (.inl y) ↔ σ.SameCycle x y := by
  constructor
  · intro hs
    have := sameCycle_rec τ (R := fun u w => σ.SameCycle (h.proj u) (h.proj w))
      ⟨fun _ => Perm.SameCycle.refl _ _, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
      (by
        intro u
        rcases hu : u.isLeft with _ | _
        · rw [h.proj_right hu]
        · rcases u with z | r
          · rw [h.proj_step, h.proj_inl]; exact ⟨1, by simp⟩
          · simp at hu) hs
    simpa [h.proj_inl] using this
  · intro hs
    exact sameCycle_rec σ (R := fun x y => τ.SameCycle (.inl x) (.inl y))
      ⟨fun _ => Perm.SameCycle.refl _ _, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
      (by intro z; obtain ⟨j, -, hj, -⟩ := h.step z; rw [← hj]; exact sameCycle_iter τ j _) hs
theorem Detour.ncyc_eq (h : Detour σ τ) : ncyc τ = ncyc σ := by
  unfold ncyc
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (Quotient.map (fun x => (Sum.inl x : D ⊕ Bool)) (fun x y hxy => (h.sameCycle_iff x y).2 hxy))
    ⟨?_, ?_⟩)
  · intro c d hcd
    induction c using Quotient.inductionOn
    induction d using Quotient.inductionOn
    exact Quotient.sound ((h.sameCycle_iff _ _).1 (Quotient.exact hcd))
  · intro c
    induction c using Quotient.inductionOn with
    | h u => exact ⟨⟦h.proj u⟧, Quotient.sound (h.reach u).symm⟩
end Detour
namespace Map
variable {D : Type u} [Finite D] [DecidableEq D]
def edgeMap : Map Bool := ⟨swap false true, 1, swap false true, by decide⟩
theorem ncyc_swap_bool : ncyc (swap false true) = 1 := by
  have h1 : ncyc (swap false true) < 2 := by
    have := ncyc_lt_card_of_ne (p := swap false true) (x := false) (by decide)
    simpa using this
  have h2 : 0 < ncyc (swap false true) := by
    unfold ncyc; exact Nat.card_pos
  omega
theorem defect_edgeMap : edgeMap.defect = 0 := by
  have hc : edgeMap.components = 1 := by
    rw [components_eq]; unfold ncomp
    have : Subsingleton (Quotient (linkSetoid edgeMap.e edgeMap.n edgeMap.f)) := by
      constructor
      intro c d
      induction c using Quotient.inductionOn
      induction d using Quotient.inductionOn
      rename_i x y
      apply Quotient.sound
      have key : ∀ z : Bool, EqvGen (linkRel edgeMap.e edgeMap.n edgeMap.f) false z := by
        intro z; cases z
        · exact EqvGen.refl _
        · exact EqvGen.rel _ _ (Or.inl rfl)
      exact EqvGen.trans _ _ _ (EqvGen.symm _ _ (key x)) (key y)
    have h1 := Nat.card_pos (α := Quotient (linkSetoid edgeMap.e edgeMap.n edgeMap.f))
    have h2 := Finite.card_le_one_iff_subsingleton.2 this
    omega
  unfold defect
  rw [hc, orbits_eq, orbits_eq, orbits_eq]
  show Nat.card Bool + 2 * 1 - (ncyc (swap false true) + ncyc 1 + ncyc (swap false true)) = 0
  rw [ncyc_swap_bool, ncyc_one]; simp
def edgeBase (M : Map D) : Map (D ⊕ Bool) :=
  ⟨Equiv.sumCongr M.e (swap false true), Equiv.sumCongr M.n 1, Equiv.sumCongr M.f (swap false true),
    by rintro (x | x) <;> simp [M.nfe]⟩
theorem edgeBase_inv (M : Map D) : (edgeBase M).Invariant (fun u => u.isLeft = true) :=
  ⟨by rintro (x | x) <;> rfl, by rintro (x | x) <;> rfl, by rintro (x | x) <;> rfl⟩
theorem defect_edgeBase (M : Map D) : (edgeBase M).defect = M.defect := by
  rw [defect_split (edgeBase_inv M)]
  have hL : ((edgeBase M).restrict (edgeBase_inv M)).defect = M.defect := by
    symm
    let φ : D ≃ {u : D ⊕ Bool // u.isLeft = true} :=
      ⟨fun x => ⟨.inl x, rfl⟩, fun u => u.1.getLeft u.2, fun x => rfl,
        fun u => Subtype.ext (Sum.inl_getLeft _ _)⟩
    exact defect_congr φ M _ (fun x => rfl) (fun x => rfl) (fun x => rfl)
  have hR : ((edgeBase M).restrict (edgeBase_inv M).compl).defect = 0 := by
    rw [← defect_edgeMap]
    symm
    let φ : Bool ≃ {u : D ⊕ Bool // ¬ u.isLeft = true} :=
      ⟨fun b => ⟨.inr b, by simp⟩, fun u => u.1.getRight (by simpa using u.2), fun b => rfl,
        fun u => Subtype.ext (Sum.inr_getRight _ _)⟩
    refine defect_congr φ edgeMap _ ?_ ?_ ?_ <;> intro b <;> cases b <;> rfl
  omega
section Split
variable (M : Map D) (a b : D)
abbrev pD : D ⊕ Bool := .inr false
abbrev qD : D ⊕ Bool := .inr true
def split1 : Map (D ⊕ Bool) := (edgeBase M).stepNF (.inl a) pD
def split2 : Map (D ⊕ Bool) := (split1 M a).stepNF (.inl b) qD
def splitNode : Map (D ⊕ Bool) := (split2 M a b).stepNF pD qD
variable {M a b}
theorem isLeft_rec {τ : Perm (D ⊕ Bool)} (hτ : ∀ u, (τ u).isLeft = u.isLeft) {u w : D ⊕ Bool}
    (h : τ.SameCycle u w) : u.isLeft = w.isLeft :=
  sameCycle_rec τ (R := fun u w => u.isLeft = w.isLeft) ⟨fun _ => rfl, fun h => h.symm,
    fun h1 h2 => h1.trans h2⟩ (fun z => (hτ z).symm) h
theorem split_e (u : D ⊕ Bool) : (splitNode M a b).e u = (edgeBase M).e u := rfl
theorem split_f_inl (hab : a ≠ b) (x : D) : (splitNode M a b).f (.inl x) =
    if M.f x = a then qD else if M.f x = b then pD else .inl (M.f x) := by
  simp only [splitNode, split2, split1, stepNF_f, Perm.mul_apply, edgeBase, Equiv.sumCongr_apply,
    Sum.map_inl]
  by_cases ha : M.f x = a
  · rw [if_pos ha, ha]; simp [swap_apply_of_ne_of_ne]
  · by_cases hb : M.f x = b
    · rw [if_neg ha, if_pos hb, hb]; simp [swap_apply_of_ne_of_ne, Ne.symm hab]
    · rw [if_neg ha, if_neg hb]; simp [swap_apply_of_ne_of_ne, ha, hb]
theorem split_f_p (_hab : a ≠ b) : (splitNode M a b).f pD = .inl b := by
  simp [splitNode, split2, split1, stepNF_f, Perm.mul_apply, edgeBase, swap_apply_of_ne_of_ne]
theorem split_f_q (hab : a ≠ b) : (splitNode M a b).f qD = .inl a := by
  simp [splitNode, split2, split1, stepNF_f, Perm.mul_apply, edgeBase, swap_apply_of_ne_of_ne,
    hab]
theorem split_detour (hab : a ≠ b) : Detour M.f (splitNode M a b).f := by
  constructor
  · intro x
    by_cases ha : M.f x = a
    · refine ⟨2, by omega, ?_, ?_⟩
      · simp only [iterate_succ_apply', iterate_zero_apply, split_f_inl hab, if_pos ha]
        rw [split_f_q hab, ha]
      · intro i h1 h2; obtain rfl : i = 1 := by omega
        simp [split_f_inl hab, ha]
    · by_cases hb : M.f x = b
      · refine ⟨2, by omega, ?_, ?_⟩
        · simp only [iterate_succ_apply', iterate_zero_apply, split_f_inl hab, if_neg ha, if_pos hb]
          rw [split_f_p hab, hb]
        · intro i h1 h2; obtain rfl : i = 1 := by omega
          simp [split_f_inl hab, hb, Ne.symm hab]
      · refine ⟨1, by omega, ?_, fun i h1 h2 => by omega⟩
        simp [split_f_inl hab, ha, hb]
  · intro r; refine ⟨1, ?_⟩
    cases r
    · simp [split_f_p hab]
    · simp [split_f_q hab]
theorem split_plain (hp : M.Plain) : (splitNode M a b).Plain := by
  rintro (x | r)
  · refine ⟨?_, ?_⟩
    · simp [split_e, edgeBase, (hp x).1]
    · simp [split_e, edgeBase, (hp x).2]
  · cases r <;> simp [split_e, edgeBase]
theorem split_faces (hab : a ≠ b) : orbits (splitNode M a b).f = orbits M.f :=
  (split_detour hab).ncyc_eq
theorem split_bridgeless (hab : a ≠ b) (hb : M.Bridgeless) (hf : ¬ M.f.SameCycle a b) :
    (splitNode M a b).Bridgeless := by
  have hd := split_detour (M := M) hab
  rintro (x | r) h
  · rw [split_e] at h
    exact hb x ((hd.sameCycle_iff x (M.e x)).1 (by simpa [edgeBase] using h))
  · have hp : (splitNode M a b).f.SameCycle pD (.inl b) := ⟨1, by simp [split_f_p hab]⟩
    have hq : (splitNode M a b).f.SameCycle qD (.inl a) := ⟨1, by simp [split_f_q hab]⟩
    cases r
    · have h' : (splitNode M a b).f.SameCycle pD qD := by simpa [split_e, edgeBase] using h
      exact hf ((hd.sameCycle_iff a b).1 (hq.symm.trans (h'.symm.trans hp)))
    · have h' : (splitNode M a b).f.SameCycle qD pD := by simpa [split_e, edgeBase] using h
      exact hf ((hd.sameCycle_iff a b).1 (hq.symm.trans (h'.trans hp)))
theorem coloring_const {N : Map (D ⊕ Bool)} {κ : D ⊕ Bool → Fin 4} (hκ : N.Coloring κ)
    {u w : D ⊕ Bool} (h : N.f.SameCycle u w) : κ u = κ w :=
  sameCycle_rec N.f (R := fun u w => κ u = κ w) ⟨fun _ => rfl, fun h => h.symm,
    fun h1 h2 => h1.trans h2⟩ (fun z => ((hκ z).1).symm) h
theorem split_coloring (hab : a ≠ b) {κ : D ⊕ Bool → Fin 4} (hκ : (splitNode M a b).Coloring κ) :
    M.Coloring (fun x => κ (.inl x)) ∧ κ (.inl a) ≠ κ (.inl b) := by
  have hd := split_detour (M := M) hab
  refine ⟨fun x => ⟨?_, ?_⟩, ?_⟩
  · exact (coloring_const hκ ((hd.sameCycle_iff x (M.f x)).2 ⟨1, by simp⟩)).symm
  · have := (hκ (.inl x)).2; simpa [split_e, edgeBase] using this
  · have e1 : κ pD = κ (.inl b) := by rw [← split_f_p (M := M) hab]; exact ((hκ pD).1).symm
    have e2 : κ qD = κ (.inl a) := by rw [← split_f_q (M := M) hab]; exact ((hκ qD).1).symm
    have := (hκ pD).2
    rw [split_e] at this
    simp only [edgeBase, Equiv.sumCongr_apply, Sum.map_inr, swap_apply_left] at this
    rw [← e1, ← e2]; exact fun h => this h
theorem split1_n_q : (split1 M a).n qD = qD := by
  simp [split1, stepNF_n, Perm.mul_apply, edgeBase, swap_apply_of_ne_of_ne]
theorem split1_f (x : D) : (split1 M a).f (.inl x) = if M.f x = a then pD else .inl (M.f x) := by
  by_cases ha : M.f x = a
  · rw [if_pos ha]; simp [split1, stepNF_f, Perm.mul_apply, edgeBase, ha]
  · rw [if_neg ha]; simp [split1, stepNF_f, Perm.mul_apply, edgeBase, swap_apply_of_ne_of_ne, ha]
theorem split1_f_p : (split1 M a).f pD = qD := by
  simp [split1, stepNF_f, Perm.mul_apply, edgeBase, swap_apply_of_ne_of_ne]
theorem split1_f_q : (split1 M a).f qD = .inl a := by
  simp [split1, stepNF_f, Perm.mul_apply, edgeBase]
theorem split1_n (x : D) : (split1 M a).n (.inl x) = if x = a then pD else .inl (M.n x) := by
  by_cases ha : x = a
  · rw [if_pos ha, ha]; simp [split1, stepNF_n, Perm.mul_apply, edgeBase]
  · rw [if_neg ha]; simp [split1, stepNF_n, Perm.mul_apply, edgeBase, swap_apply_of_ne_of_ne, ha]
theorem split1_n_p : (split1 M a).n pD = .inl (M.n a) := by
  simp [split1, stepNF_n, Perm.mul_apply, edgeBase]
theorem split2_n (hab : a ≠ b) (x : D) : (split2 M a b).n (.inl x) =
    if x = a then pD else if x = b then qD else .inl (M.n x) := by
  by_cases ha : x = a
  · rw [if_pos ha, ha]
    simp [split2, stepNF_n, Perm.mul_apply, swap_apply_of_ne_of_ne, hab, split1_n]
  · by_cases hb : x = b
    · rw [if_neg ha, if_pos hb, hb]
      simp [split2, stepNF_n, Perm.mul_apply, split1_n_q]
    · rw [if_neg ha, if_neg hb]
      simp [split2, stepNF_n, Perm.mul_apply, swap_apply_of_ne_of_ne, hb, split1_n, ha]
theorem split2_f (hab : a ≠ b) (x : D) : (split2 M a b).f (.inl x) =
    if M.f x = a then pD else if M.f x = b then qD else .inl (M.f x) := by
  by_cases ha : M.f x = a
  · rw [if_pos ha]
    simp [split2, stepNF_f, Perm.mul_apply, split1_f, ha, swap_apply_of_ne_of_ne]
  · by_cases hb : M.f x = b
    · rw [if_neg ha, if_pos hb]
      simp [split2, stepNF_f, Perm.mul_apply, split1_f, hb, Ne.symm hab]
    · rw [if_neg ha, if_neg hb]
      simp [split2, stepNF_f, Perm.mul_apply, split1_f, ha, hb, swap_apply_of_ne_of_ne]
theorem split2_f_p (_hab : a ≠ b) : (split2 M a b).f pD = .inl b := by
  simp [split2, stepNF_f, Perm.mul_apply, split1_f_p]
theorem split2_f_q (hab : a ≠ b) : (split2 M a b).f qD = .inl a := by
  simp [split2, stepNF_f, Perm.mul_apply, split1_f_q, swap_apply_of_ne_of_ne, hab]
theorem conn_isLeft {N : Map (D ⊕ Bool)} (he : ∀ u, (N.e u).isLeft = u.isLeft)
    (hn : ∀ u, (N.n u).isLeft = u.isLeft) (hf : ∀ u, (N.f u).isLeft = u.isLeft) {u w : D ⊕ Bool}
    (h : N.Conn u w) : u.isLeft = w.isLeft := by
  refine eqvGen_le (S := fun u w : D ⊕ Bool => u.isLeft = w.isLeft)
    ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩ ?_ h
  rintro x y (rfl | rfl | rfl)
  · exact (he x).symm
  · exact (hn x).symm
  · exact (hf x).symm
theorem split_defect (hab : a ≠ b) (hn : M.n.SameCycle a b) (hf : ¬ M.f.SameCycle a b) :
    (splitNode M a b).defect = M.defect := by
  have d0 := defect_edgeBase M
  have hBe : ∀ u, ((edgeBase M).e u).isLeft = u.isLeft := by rintro (_ | _) <;> rfl
  have hBn : ∀ u, ((edgeBase M).n u).isLeft = u.isLeft := by rintro (_ | _) <;> rfl
  have hBf : ∀ u, ((edgeBase M).f u).isLeft = u.isLeft := by rintro (_ | _) <;> rfl
  have c1n : ¬ (edgeBase M).n.SameCycle (.inl a) pD := fun h => by
    have := isLeft_rec hBn h; simp at this
  have c1f : ¬ (edgeBase M).f.SameCycle (.inl a) pD := fun h => by
    have := isLeft_rec hBf h; simp at this
  have c1c : ¬ (edgeBase M).Conn (.inl a) pD := fun h => by
    have := conn_isLeft hBe hBn hBf h; simp at this
  have d1 := defect_stepNF_mm_join (edgeBase M) (.inl a) pD c1n c1f c1c
  have c2n : ¬ (split1 M a).n.SameCycle (.inl b) qD := fun h => by
    have := h.eq_of_right (show (split1 M a).n qD = qD from split1_n_q); simp at this
  have hd1 : Detour M.f (split1 M a).f := by
    constructor
    · intro x
      by_cases ha : M.f x = a
      · refine ⟨3, by omega, ?_, ?_⟩
        · simp [split1_f, ha, split1_f_p, split1_f_q]
        · intro i h1 h2
          rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
          · simp [split1_f, ha]
          · simp [split1_f, ha, split1_f_p]
      · exact ⟨1, by omega, by simp [split1_f, ha], fun i h1 h2 => by omega⟩
    · intro r; cases r
      · exact ⟨2, by simp [split1_f_p, split1_f_q]⟩
      · exact ⟨1, by simp [split1_f_q]⟩
  have hq1 : (split1 M a).f.SameCycle qD (.inl a) := ⟨1, by simp [split1_f_q]⟩
  have c2f : ¬ (split1 M a).f.SameCycle (.inl b) qD := fun h =>
    hf ((hd1.sameCycle_iff b a).1 (h.trans hq1)).symm
  have hab1 : (split1 M a).n.SameCycle (.inl a) (.inl b) := by
    refine sameCycle_of_step (fun x => ?_) hn
    by_cases ha : x = a
    · exact ⟨2, by simp [split1_n, ha, split1_n_p]⟩
    · exact ⟨1, by simp [split1_n, ha]⟩
  have c2c : (split1 M a).Conn (.inl b) qD :=
    EqvGen.trans _ _ _ (EqvGen.symm _ _ ((split1 M a).conn_of_sameCycle_n hab1))
      (EqvGen.symm _ _ ((split1 M a).conn_of_sameCycle_f hq1))
  have d2 := defect_stepNF_mm_conn (split1 M a) (.inl b) qD c2n c2f c2c
  have hab2 : (split2 M a b).n.SameCycle (.inl a) (.inl b) := by
    refine sameCycle_of_step (fun x => ?_) hn
    by_cases ha : x = a
    · refine ⟨2, ?_⟩
      have : (split2 M a b).n pD = .inl (M.n a) := by
        simp [split2, stepNF_n, Perm.mul_apply, swap_apply_of_ne_of_ne, split1_n_p]
      simp [split2_n hab, ha, this]
    · by_cases hb : x = b
      · refine ⟨2, ?_⟩
        have : (split2 M a b).n qD = .inl (M.n b) := by
          simp [split2, stepNF_n, Perm.mul_apply, split1_n, Ne.symm hab]
        simp [split2_n hab, hb, Ne.symm hab, this]
      · exact ⟨1, by simp [split2_n hab, ha, hb]⟩
  have c3n : (split2 M a b).n.SameCycle pD qD := by
    have h1 : (split2 M a b).n.SameCycle (.inl a) pD := ⟨1, by simp [split2_n hab]⟩
    have h2 : (split2 M a b).n.SameCycle (.inl b) qD := ⟨1, by simp [split2_n hab, Ne.symm hab]⟩
    exact h1.symm.trans (hab2.trans h2)
  have c3f : (split2 M a b).f.SameCycle pD qD := by
    have hm : (swap a b * M.f).SameCycle a b :=
      (sameCycle_swapL_iff_join M.f a b hf a b).2 (Or.inr (Or.inl ⟨Perm.SameCycle.refl _ _,
        Perm.SameCycle.refl _ _⟩))
    have hab3 : (split2 M a b).f.SameCycle (.inl a) (.inl b) := by
      refine sameCycle_of_step (σ := swap a b * M.f) (fun x => ?_) hm
      by_cases ha : M.f x = a
      · exact ⟨2, by simp [split2_f hab, ha, split2_f_p hab, Perm.mul_apply]⟩
      · by_cases hb : M.f x = b
        · exact ⟨2, by simp [split2_f hab, hb, split2_f_q hab, Perm.mul_apply, Ne.symm hab]⟩
        · exact ⟨1, by simp [split2_f hab, ha, hb, Perm.mul_apply, swap_apply_of_ne_of_ne]⟩
    have h1 : (split2 M a b).f.SameCycle pD (.inl b) := ⟨1, by simp [split2_f_p hab]⟩
    have h2 : (split2 M a b).f.SameCycle qD (.inl a) := ⟨1, by simp [split2_f_q hab]⟩
    exact h1.trans (hab3.symm.trans h2.symm)
  have c3c : (splitNode M a b).Conn pD qD := EqvGen.rel _ _ (Or.inl (by simp [split_e, edgeBase]))
  have d3 := defect_stepNF_ss (split2 M a b) pD qD (by simp) c3n c3f c3c
  have e1 : (split1 M a).defect = (edgeBase M).defect := d1
  have e2 : (split2 M a b).defect = (split1 M a).defect + 2 := d2
  have e3 : (splitNode M a b).defect + 2 = (split2 M a b).defect := d3
  omega
theorem split_planar (hab : a ≠ b) (hn : M.n.SameCycle a b) (hf : ¬ M.f.SameCycle a b)
    (hP : M.Planar) : (splitNode M a b).Planar := by
  rw [planar_iff_defect] at hP ⊢; rw [split_defect hab hn hf, hP]
end Split
end Map
end FCT
end

-- FCT.Cut
section
namespace FCT.Map
open Equiv Function FCT.Dred
universe u
variable {D : Type u} [DecidableEq D] [Finite D] (G : Map D)
def CutK (K : D → Prop) (s : D) : Prop := K s ∧ ¬ K (G.e s)
def Kc (K : D → Prop) : D → Prop := fun z => ¬ K z
variable {G}
theorem shrink_fe (hp : G.Plain) (K : D → Prop) (x : {z // G.Outer K z}) :
    frPerm G.f (G.Outer K) (G.e x.1) = ((G.shrink (G.Outer K)).n.symm x).1 := by
  rw [← f_e_eq, shrink_f, shrink_e G hp (G.outer_eclosed hp K)]
theorem ordO (hp : G.Plain) (K : D → Prop) (y : {z // G.Outer K z}) :
    frPerm G.f (G.Outer K) (G.e ((G.shrink (G.Outer K)).n y).1) = y.1 := by
  rw [shrink_fe hp]; simp
theorem cutK_n (hp : G.Plain) {K : D → Prop} (hK : G.NClosed K) (y : {z // G.Outer K z})
    (hy : G.CutK K y.1) : G.CutK K ((G.shrink (G.Outer K)).n y).1 := by
  set z := ((G.shrink (G.Outer K)).n y).1 with hz
  have hzO : G.Outer K z := ((G.shrink (G.Outer K)).n y).2
  have hez : G.Outer K (G.e z) := (G.outer_eclosed hp K z).2 hzO
  have h := ordO hp K y
  rw [← hz] at h
  obtain ⟨j, hj, hyj, -, hI⟩ := isFR_frPerm G.f (G.Outer K) hez
  rw [h] at hyj
  have hKz : K z := by
    by_contra hKz
    have h1 : ¬ K (G.f (G.e z)) := by
      rw [f_e_eq, G.nclosed_symm hK]; exact hKz
    rcases Nat.lt_or_ge 1 j with h2 | h2
    · have := hI 1 Nat.one_pos h2
      simp only [Function.iterate_one] at this
      exact this (fun hh => h1 hh.1)
    · have : j = 1 := by omega
      subst this
      simp only [Function.iterate_one] at hyj
      exact h1 (hyj ▸ hy.1)
  exact ⟨hKz, fun h' => hzO ⟨hKz, h'⟩⟩
theorem cutK_rd (hp : G.Plain) {K : D → Prop} (hK : G.NClosed K) (r0 : {z // G.Outer K z})
    (h0 : G.CutK K r0.1) (i : ℕ) : G.CutK K ((G.shrink (G.Outer K)).rd r0 i).1 := by
  induction i with
  | zero => exact h0
  | succ i ih =>
    show G.CutK K ((G.shrink (G.Outer K)).n^[i + 1] r0).1
    rw [Function.iterate_succ_apply']
    exact cutK_n hp hK _ ih
open FCT.Bulk in
theorem ringVec_reverse {n : ℕ} {v : List ℕ} (h : RingVec n v) : RingVec n v.reverse := by
  obtain ⟨hl, hd, hp, hw⟩ := h
  have g : ∀ j, j ≤ n → Dred.get v.reverse j = Dred.get v (n - j) := by
    intro j hj; rw [get_reverse (by rw [hl]; omega), hl, Nat.add_sub_cancel]
  refine ⟨by rw [List.length_reverse, hl], fun d hd' => hd d (List.mem_reverse.1 hd'),
    fun p h1 h2 => ?_, ?_⟩
  · rw [g p h2, g (p - 1) (by omega), Nat.xor_comm]
    have := hp (n - p + 1) (by omega) (by omega)
    rwa [show n - p + 1 - 1 = n - p by omega, show n - p + 1 = n - (p - 1) by omega] at this
  · rw [g 0 (by omega), g n le_rfl, Nat.sub_zero, Nat.sub_self, Nat.xor_comm]; exact hw
open FCT.Bulk in
theorem not_ringVec0 {v : List ℕ} (h : RingVec 0 v) : False := h.2.2.2 (Nat.xor_self _)
open FCT.Bulk in
theorem meet_le3 {k : ℕ} (hk : 0 < k) (hk3 : k ≤ 3) {Λ1 Λ2 : List ℕ → Prop}
    (hP1 : PermClosed Λ1) (hP2 : PermClosed Λ2)
    (hR1 : ∀ v, Λ1 v → RingVec (k - 1) v) (hR2 : ∀ v, Λ2 v → RingVec (k - 1) v)
    (h1 : ∃ v, Λ1 v) (h2 : ∃ v, Λ2 v) : ∃ v, Λ1 v ∧ Λ2 v := by
  interval_cases k
  · obtain ⟨v, hv⟩ := h1; exact (not_ringVec0 (hR1 v hv)).elim
  · exact meet2 hP1 hP2 hR1 hR2 h1 h2
  · exact meet3 hP1 hP2 hR1 hR2 h1 h2
theorem split_color (hmin : G.MinBelow) {E : Type u} [DecidableEq E] [Finite E] (M : Map E)
    (hP : M.Planar) (hp : M.Plain) (hb : M.Bridgeless) (hfew : orbits M.f < orbits G.f)
    {a b : E} (hab : a ≠ b) (hn : M.n.SameCycle a b) (hf : ¬ M.f.SameCycle a b) :
    ∃ κ, M.Coloring κ ∧ κ a ≠ κ b := by
  obtain ⟨κ, hκ⟩ := hmin _ (splitNode M a b) (split_planar hab hn hf hP) (split_plain hp)
    (split_bridgeless hab hb hf) (by rw [split_faces hab]; exact hfew)
  exact ⟨_, split_coloring hab hκ⟩
theorem sameCycle_shrink_f {K : D → Prop} {x y : {z // K z}}
    (h : (G.shrink K).f.SameCycle x y) : G.f.SameCycle x.1 y.1 :=
  sameCycle_of_frPerm G.f K ((Perm.sameCycle_subtypePerm (h := (G.ctr_invariant K).f)).1 h)
section Hub
variable (hp : G.Plain) {K : D → Prop} (hK : G.NClosed K) (r0 : {z // G.Outer K z})
  (h0 : G.CutK K r0.1) {k : ℕ} (hk : 0 < k)
  (hper : minimalPeriod (G.shrink (G.Outer K)).n r0 = k)
  (hcut : ∀ s, G.CutK K s → ∃ i < k, s = ((G.shrink (G.Outer K)).rd r0 i).1)
  (hface : ∀ i m, i < k → m < k →
    G.f.SameCycle ((G.shrink (G.Outer K)).rd r0 i).1 ((G.shrink (G.Outer K)).rd r0 m).1 → i = m)
include hp hK h0 hk hper hcut hface in
theorem ordT (i : ℕ) (hi : i < k) :
    frPerm G.f (G.Outer (Kc K)) ((G.shrink (G.Outer K)).rd r0 i).1 =
      G.e ((G.shrink (G.Outer K)).rd r0 (i + 1)).1 := by
  set O := G.shrink (G.Outer K)
  have rdm := rd_mod' (O := O) (r0 := r0) hper
  have hc := cutK_rd hp hK r0 h0 i
  have hdi : G.Outer (Kc K) (O.rd r0 i).1 := fun h => h.1 hc.1
  obtain ⟨j, hj, hyj, hyO, hI⟩ := isFR_frPerm G.f (G.Outer (Kc K)) hdi
  set y := frPerm G.f (G.Outer (Kc K)) (O.rd r0 i).1 with hy
  have hny : ¬ K y := by
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [hyj, Function.iterate_succ_apply']
    set w := (⇑G.f)^[j'] (O.rd r0 i).1
    have hew : ¬ K (G.e w) := by
      rcases Nat.eq_zero_or_pos j' with h | h
      · subst h; exact hc.2
      · have := hI j' h (by omega)
        by_contra hh; exact this (fun h' => h'.2 hh)
    rw [show G.f w = G.f (G.e (G.e w)) by rw [(hp w).1], f_e_eq, G.nclosed_symm hK]
    exact hew
  have hey : G.CutK K (G.e y) := by
    refine ⟨?_, by rw [(hp y).1]; exact hny⟩
    by_contra h; exact hyO ⟨hny, h⟩
  obtain ⟨j2, hj2, hj2e⟩ := hcut _ hey
  set m := (j2 + k - 1) % k with hm
  have hdm : O.rd r0 (m + 1) = O.rd r0 j2 := by
    rw [rdm (m + 1), rdm j2, hm, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show j2 + k - 1 + 1 = j2 + k by omega, Nat.add_mod_right]
  have h1 : G.f.SameCycle (O.rd r0 i).1 y := by
    rw [hyj]; exact sameCycle_iter _ _ _
  have h2 : G.f.SameCycle y (O.rd r0 m).1 := by
    have := ordO hp K (O.rd r0 m)
    rw [show O.n (O.rd r0 m) = O.rd r0 (m + 1) from (iterate_succ_apply' _ _ _).symm, hdm,
      ← hj2e, (hp y).1] at this
    rw [← this]
    exact sameCycle_of_frPerm G.f (G.Outer K) ⟨1, by simp⟩
  have him := hface i m hi (Nat.mod_lt _ hk) (h1.trans h2)
  rw [him, hdm, ← hj2e, (hp y).1]
noncomputable def dI (i : ℕ) : {z // G.Outer (Kc K) z} :=
  ⟨G.e ((G.shrink (G.Outer K)).rd r0 i).1, fun h => h.2 (by
    rw [(hp _).1]; exact (cutK_rd hp hK r0 h0 i).1)⟩
noncomputable def dK (i : ℕ) : {z // G.Outer (Kc K) z} :=
  ⟨((G.shrink (G.Outer K)).rd r0 i).1, fun h => h.1 (cutK_rd hp hK r0 h0 i).1⟩
include hper in
theorem dI_mod (i : ℕ) : dI hp hK r0 h0 i = dI hp hK r0 h0 (i % k) := by
  unfold dI; congr 2; rw [rd_mod' hper]
include hp hK h0 hk hper hcut hface in
theorem I_f_dK (i : ℕ) (hi : i < k) :
    (G.shrink (G.Outer (Kc K))).f (dK hp hK r0 h0 i) = dI hp hK r0 h0 (i + 1) :=
  Subtype.ext (by rw [shrink_f]; exact ordT hp hK r0 h0 hk hper hcut hface i hi)
theorem I_e_dI (i : ℕ) :
    (G.shrink (G.Outer (Kc K))).e (dI hp hK r0 h0 i) = dK hp hK r0 h0 i :=
  Subtype.ext (by rw [shrink_e G hp (G.outer_eclosed hp _)]; exact (hp _).1)
include hp hK h0 hk hper hcut hface in
theorem I_n_dI (i : ℕ) :
    (G.shrink (G.Outer (Kc K))).n (dI hp hK r0 h0 (i + 1)) = dI hp hK r0 h0 i := by
  set I := G.shrink (G.Outer (Kc K))
  have h1 : dI hp hK r0 h0 (i + 1) = dI hp hK r0 h0 (i % k + 1) := by
    rw [dI_mod hp hK r0 h0 hper (i + 1), dI_mod hp hK r0 h0 hper (i % k + 1), Nat.mod_add_mod]
  have h2 : I.f (I.e (dI hp hK r0 h0 (i % k))) = I.n.symm (dI hp hK r0 h0 (i % k)) := f_e_eq _ _
  rw [I_e_dI, I_f_dK hp hK r0 h0 hk hper hcut hface _ (Nat.mod_lt _ hk)] at h2
  rw [h1, h2, Equiv.apply_symm_apply, ← dI_mod hp hK r0 h0 hper]
include hp hK h0 hk hper hcut hface in
theorem I_rd (j : ℕ) :
    (G.shrink (G.Outer (Kc K))).rd (dI hp hK r0 h0 0) j = dI hp hK r0 h0 (j * (k - 1)) := by
  induction j with
  | zero => simp [rd]
  | succ j ih =>
    show (⇑(G.shrink (G.Outer (Kc K))).n)^[j + 1] _ = _
    rw [iterate_succ_apply']
    show (G.shrink (G.Outer (Kc K))).n ((G.shrink (G.Outer (Kc K))).rd _ j) = _
    rw [ih, dI_mod hp hK r0 h0 hper (j * (k - 1)),
      show (j * (k - 1)) % k = ((j + 1) * (k - 1) + 1) % k by
        rw [show (j + 1) * (k - 1) + 1 = j * (k - 1) + k by
          rw [Nat.add_mul, one_mul]; omega, Nat.add_mod_right],
      ← dI_mod hp hK r0 h0 hper, I_n_dI hp hK r0 h0 hk hper hcut hface]
theorem modEq_rev {k i : ℕ} (hi : i < k) : ((k - 1 - i) * (k - 1)) % k = (i + 1) % k := by
  set a := k - 1 - i
  have e1 : a * (k - 1) + a = a * k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · omega
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp [Nat.mul_add]
  have e2 : (i + 1) + a = k := by omega
  have : a * (k - 1) ≡ i + 1 [MOD k] := by
    apply Nat.ModEq.add_right_cancel' a
    rw [e1, e2]
    exact (Nat.modEq_zero_iff_dvd.2 (Dvd.intro_left a rfl)).trans (Nat.modEq_zero_iff_dvd.2 dvd_rfl).symm
  exact this
include hp hK h0 hk hper hcut hface in
theorem dI_inj {a b : ℕ} (ha : a < k) (hb : b < k)
    (h : dI hp hK r0 h0 a = dI hp hK r0 h0 b) : a = b := by
  have h1 : ((G.shrink (G.Outer K)).rd r0 a).1 = ((G.shrink (G.Outer K)).rd r0 b).1 := by
    have := congrArg (fun z => G.e z.1) h
    simpa [dI, (hp _).1] using this
  exact iter_inj _ _ (hper ▸ ha) (hper ▸ hb) (Subtype.ext h1)
include hp hK h0 hk hper hcut hface in
theorem I_period :
    minimalPeriod (G.shrink (G.Outer (Kc K))).n (dI hp hK r0 h0 0) = k := by
  set I := G.shrink (G.Outer (Kc K))
  have hP : IsPeriodicPt I.n k (dI hp hK r0 h0 0) := by
    show I.rd _ k = _
    rw [I_rd hp hK r0 h0 hk hper hcut hface, dI_mod hp hK r0 h0 hper, Nat.mul_mod_right]
  have hpos := hP.minimalPeriod_pos hk
  have hle := hP.minimalPeriod_le hk
  by_contra hne
  set p := minimalPeriod I.n (dI hp hK r0 h0 0)
  have hlt : p < k := lt_of_le_of_ne hle hne
  have h1 : I.rd (dI hp hK r0 h0 0) p = dI hp hK r0 h0 0 := iterate_minimalPeriod
  rw [I_rd hp hK r0 h0 hk hper hcut hface, dI_mod hp hK r0 h0 hper] at h1
  have h2 := dI_inj hp hK r0 h0 hk hper hcut hface (Nat.mod_lt _ hk) hk h1
  have h3 : (p * (k - 1) + p) % k = p % k := by rw [Nat.add_mod, h2]; simp
  have h4 : p * (k - 1) + p = p * k := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp [Nat.mul_add]
  rw [h4, Nat.mul_mod_left, Nat.mod_eq_of_lt hlt] at h3
  omega
include hp hK h0 hk hper hcut hface in
theorem cut_glue {κO : {z // G.Outer K z} → Fin 4} (hO : (G.shrink (G.Outer K)).Coloring κO)
    {κI : {z // G.Outer (Kc K) z} → Fin 4} (hI : (G.shrink (G.Outer (Kc K))).Coloring κI)
    (htr : ∀ i < k, κO ((G.shrink (G.Outer K)).rd r0 i) = κI (dK hp hK r0 h0 i)) :
    G.FourColorable := by
  classical
  have hOc : ∀ z, K z → G.Outer (Kc K) z := fun z hz h => h.1 hz
  refine G.glue hp hK hO (liftCol κI) ?_ ?_ ?_
  · intro z hz
    rw [liftCol_of κI (hOc _ hz.2), liftCol_of κI (hOc _ hz.1)]
    have := (hI ⟨z, hOc _ hz.1⟩).2
    rwa [show (G.shrink (G.Outer (Kc K))).e ⟨z, hOc _ hz.1⟩ = ⟨G.e z, hOc _ hz.2⟩ from
      Subtype.ext (shrink_e G hp (G.outer_eclosed hp _) _)] at this
  · intro z hz
    have hf := G.mem_f_of_inner hp hK hz
    rw [liftCol_of κI (hOc _ hf), liftCol_of κI (hOc _ hz.1)]
    have := (hI ⟨z, hOc _ hz.1⟩).1
    rwa [show (G.shrink (G.Outer (Kc K))).f ⟨z, hOc _ hz.1⟩ = ⟨G.f z, hOc _ hf⟩ from
      Subtype.ext (by rw [shrink_f]; exact frPerm_eq_of_mem _ _ (hOc _ hz.1) (hOc _ hf))] at this
  · intro s hs hes
    obtain ⟨i, hi, rfl⟩ := hcut s ⟨hs, hes⟩
    rw [liftCol_of κO ((G.shrink (G.Outer K)).rd r0 i).2, liftCol_of κI (hOc _ hs)]
    exact htr i hi
include hp hK h0 hk hper hcut hface in
theorem cut_of_meet (h : ∃ v, (G.shrink (G.Outer K)).nodeSet r0 k v ∧
    (G.shrink (G.Outer (Kc K))).nodeSet (dI hp hK r0 h0 0) k v.reverse) : G.FourColorable := by
  obtain ⟨v, ⟨κO, hO, rfl⟩, ⟨κI, hI, hrev⟩⟩ := h
  refine cut_glue hp hK r0 h0 hk hper hcut hface hO hI fun i hi => Fin.ext ?_
  have hl := nodeVec_length (O := G.shrink (G.Outer K)) (r0 := r0) (k := k) κO
  rw [← get_nodeVec κO hi]
  have e1 := get_reverse (v := (G.shrink (G.Outer K)).nodeVec r0 k κO) (i := k - 1 - i)
    (by rw [hl]; omega)
  rw [hl, show k - 1 - (k - 1 - i) = i by omega, hrev,
    get_nodeVec κI (show k - 1 - i < k by omega), I_rd hp hK r0 h0 hk hper hcut hface,
    dI_mod hp hK r0 h0 hper, modEq_rev hi, ← dI_mod hp hK r0 h0 hper,
    ← I_f_dK hp hK r0 h0 hk hper hcut hface i hi, (hI _).1] at e1
  exact e1.symm
open FCT.Bulk in
include hp hK h0 hk hper hcut hface in
theorem cut_sets (hP : G.Planar) :
    KClosed ((G.shrink (G.Outer K)).nodeSet r0 k) ∧ PermClosed ((G.shrink (G.Outer K)).nodeSet r0 k) ∧
    (∀ v, (G.shrink (G.Outer K)).nodeSet r0 k v → RingVec (k - 1) v) ∧
    KClosed (fun v => (G.shrink (G.Outer (Kc K))).nodeSet (dI hp hK r0 h0 0) k v.reverse) ∧
    PermClosed (fun v => (G.shrink (G.Outer (Kc K))).nodeSet (dI hp hK r0 h0 0) k v.reverse) ∧
    (∀ v, (G.shrink (G.Outer (Kc K))).nodeSet (dI hp hK r0 h0 0) k v.reverse → RingVec (k - 1) v) := by
  have hOP := G.planar_shrink hp (G.outer_eclosed hp K) hP
  have hOp := G.plain_shrink hp (G.outer_eclosed hp K)
  have hIP := G.planar_shrink hp (G.outer_eclosed hp (Kc K)) hP
  have hIp := G.plain_shrink hp (G.outer_eclosed hp (Kc K))
  have hIper := I_period hp hK r0 h0 hk hper hcut hface
  have hk' : k = k - 1 + 1 := by omega
  refine ⟨nodeSet_kclosed hOP hOp hk hper, nodeSet_perm, fun v hv => ?_,
    kclosed_reverse (nodeSet_kclosed hIP hIp hk hIper), permClosed_reverse nodeSet_perm,
    fun v hv => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := nodeSet_proper hk hper v hv
    exact ringVec_of_proper (hk' ▸ h1) h2 (hk' ▸ h3)
  · obtain ⟨h1, h2, h3⟩ := nodeSet_proper hk hIper _ hv
    have := ringVec_of_proper (n := k - 1) (hk' ▸ h1) h2 (hk' ▸ h3)
    simpa using ringVec_reverse this
include hp hK h0 hk hper hcut hface in
theorem cut_le3 (hP : G.Planar) (hb : G.Bridgeless) (hmin : G.MinBelow) (hk3 : k ≤ 3)
    (hin : ∃ z, ∀ i, G.Inner K ((⇑G.f)^[i] z)) (hout : ∃ z, ∀ i, G.Inner (Kc K) ((⇑G.f)^[i] z)) :
    G.FourColorable := by
  classical
  obtain ⟨hK1, hP1, hR1, hK2, hP2, hR2⟩ := cut_sets hp hK r0 h0 hk hper hcut hface hP
  obtain ⟨zi, hzi⟩ := hin
  obtain ⟨zo, hzo⟩ := hout
  obtain ⟨κO, hO⟩ := hmin _ (G.shrink (G.Outer K)) (G.planar_shrink hp (G.outer_eclosed hp K) hP)
    (G.plain_shrink hp (G.outer_eclosed hp K)) (G.bridgeless_shrink hp (G.outer_eclosed hp K) hb)
    (G.faces_shrink_lt _ (z := zi) fun i h => h (hzi i))
  obtain ⟨κI, hI⟩ := hmin _ (G.shrink (G.Outer (Kc K)))
    (G.planar_shrink hp (G.outer_eclosed hp _) hP)
    (G.plain_shrink hp (G.outer_eclosed hp _)) (G.bridgeless_shrink hp (G.outer_eclosed hp _) hb)
    (G.faces_shrink_lt _ (z := zo) fun i h => h (hzo i))
  apply cut_of_meet hp hK r0 h0 hk hper hcut hface
  exact meet_le3 hk hk3 hP1 hP2 hR1 hR2 ⟨_, κO, hO, rfl⟩ ⟨((G.shrink (G.Outer (Kc K))).nodeVec (dI hp hK r0 h0 0) k κI).reverse, κI, hI,
    List.reverse_reverse _⟩
include hface in
theorem O_face_ne {a b : ℕ} (ha : a < k) (hb : b < k) (hab : a ≠ b) :
    ¬ (G.shrink (G.Outer K)).f.SameCycle ((G.shrink (G.Outer K)).rd r0 a)
      ((G.shrink (G.Outer K)).rd r0 b) :=
  fun h => hab (hface a b ha hb (sameCycle_shrink_f h))
include hp hK h0 hface in
theorem I_face_ne {a b : ℕ} (ha : a < k) (hb : b < k) (hab : a ≠ b) :
    ¬ (G.shrink (G.Outer (Kc K))).f.SameCycle (dI hp hK r0 h0 (a + 1)) (dI hp hK r0 h0 (b + 1)) := by
  intro h
  have h1 := sameCycle_shrink_f h
  have e : ∀ c, G.f.SameCycle (dI hp hK r0 h0 (c + 1)).1 ((G.shrink (G.Outer K)).rd r0 c).1 := by
    intro c
    have := ordO hp K ((G.shrink (G.Outer K)).rd r0 c)
    rw [show (G.shrink (G.Outer K)).n ((G.shrink (G.Outer K)).rd r0 c) =
      (G.shrink (G.Outer K)).rd r0 (c + 1) from (iterate_succ_apply' _ _ _).symm] at this
    show G.f.SameCycle (G.e _) _
    rw [← this]
    exact sameCycle_of_frPerm G.f (G.Outer K) ⟨1, by simp⟩
  exact hab (hface a b ha hb (((e a).symm.trans h1).trans (e b)))
theorem rd_sameCycle {E : Type u} (M : Map E) (r : E) (i j : ℕ) :
    M.n.SameCycle (M.rd r i) (M.rd r j) :=
  (sameCycle_iter M.n i r).symm.trans (sameCycle_iter M.n j r)
open FCT.Bulk in
include hp hK h0 hk hper hcut hface in
theorem cut_eq4 (hP : G.Planar) (hb : G.Bridgeless) (hmin : G.MinBelow) (hk4 : k = 4)
    (hin : ∃ z, ∀ i, G.Inner K ((⇑G.f)^[i] z)) (hout : ∃ z, ∀ i, G.Inner (Kc K) ((⇑G.f)^[i] z)) :
    G.FourColorable := by
  classical
  subst hk4
  obtain ⟨hK1, hP1, hR1, hK2, hP2, hR2⟩ := cut_sets hp hK r0 h0 hk hper hcut hface hP
  obtain ⟨zi, hzi⟩ := hin
  obtain ⟨zo, hzo⟩ := hout
  set O := G.shrink (G.Outer K)
  set I := G.shrink (G.Outer (Kc K))
  have hOP := G.planar_shrink hp (G.outer_eclosed hp K) hP
  have hOp := G.plain_shrink hp (G.outer_eclosed hp K)
  have hOb := G.bridgeless_shrink hp (G.outer_eclosed hp K) hb
  have hOf : orbits O.f < orbits G.f := G.faces_shrink_lt _ (z := zi) fun i h => h (hzi i)
  have hIP := G.planar_shrink hp (G.outer_eclosed hp (Kc K)) hP
  have hIp := G.plain_shrink hp (G.outer_eclosed hp (Kc K))
  have hIb := G.bridgeless_shrink hp (G.outer_eclosed hp (Kc K)) hb
  have hIf : orbits I.f < orbits G.f := G.faces_shrink_lt _ (z := zo) fun i h => h (hzo i)
  have hIper := I_period hp hK r0 h0 hk hper hcut hface
  have Ord : ∀ a b, a < 4 → b < 4 → a ≠ b → O.rd r0 a ≠ O.rd r0 b :=
    fun a b ha hb hab h => hab (iter_inj _ _ (hper ▸ ha) (hper ▸ hb) h)
  have Ird : ∀ a b, a < 4 → b < 4 → a ≠ b → dI hp hK r0 h0 a ≠ dI hp hK r0 h0 b :=
    fun a b ha hb hab h => hab (dI_inj hp hK r0 h0 hk hper hcut hface ha hb h)
  have sO : ∀ a b, a < 4 → b < 4 → a ≠ b → ∃ v, O.nodeSet r0 4 v ∧ Dred.get v a ≠ Dred.get v b := by
    intro a b ha hb hab
    obtain ⟨κ, hκ, hne⟩ := split_color hmin O hOP hOp hOb hOf (Ord a b ha hb hab)
      (rd_sameCycle O r0 a b) (O_face_ne r0 hface ha hb hab)
    refine ⟨_, ⟨κ, hκ, rfl⟩, ?_⟩
    rw [get_nodeVec κ ha, get_nodeVec κ hb]
    exact fun h => hne (Fin.ext h)
  have sI : ∀ a b, a < 4 → b < 4 → a ≠ b → ∃ κ, I.Coloring κ ∧
      κ (dI hp hK r0 h0 (a + 1)) ≠ κ (dI hp hK r0 h0 (b + 1)) := by
    intro a b ha hb hab
    have hd : dI hp hK r0 h0 (a + 1) ≠ dI hp hK r0 h0 (b + 1) := by
      intro h
      rw [dI_mod hp hK r0 h0 hper (a + 1), dI_mod hp hK r0 h0 hper (b + 1)] at h
      have := dI_inj hp hK r0 h0 hk hper hcut hface (Nat.mod_lt _ hk) (Nat.mod_lt _ hk) h
      omega
    have hn : I.n.SameCycle (dI hp hK r0 h0 (a + 1)) (dI hp hK r0 h0 (b + 1)) := by
      have e : ∀ c, dI hp hK r0 h0 (c + 1) = I.rd (dI hp hK r0 h0 0) ((4 - (c + 1) % 4) % 4) := by
        intro c
        rw [I_rd hp hK r0 h0 hk hper hcut hface, dI_mod hp hK r0 h0 hper (c + 1),
          dI_mod hp hK r0 h0 hper ((4 - (c + 1) % 4) % 4 * (4 - 1))]
        congr 1; omega
      rw [e a, e b]; exact rd_sameCycle I _ _ _
    exact split_color hmin I hIP hIp hIb hIf hd hn (I_face_ne hp hK r0 h0 hface ha hb hab)
  have tI : ∀ κ, I.Coloring κ → ∀ j, j < 4 →
      Dred.get (I.nodeVec (dI hp hK r0 h0 0) 4 κ).reverse j = (κ (dI hp hK r0 h0 (j + 1))).val := by
    intro κ hκ j hj
    rw [get_reverse (by rw [nodeVec_length]; exact hj), nodeVec_length,
      get_nodeVec κ (by omega), I_rd hp hK r0 h0 hk hper hcut hface, dI_mod hp hK r0 h0 hper,
      dI_mod hp hK r0 h0 hper (j + 1)]
    congr 3; omega
  have sI' : ∀ a b, a < 4 → b < 4 → a ≠ b → ∃ v, I.nodeSet (dI hp hK r0 h0 0) 4 v.reverse ∧
      Dred.get v a ≠ Dred.get v b := by
    intro a b ha hb hab
    obtain ⟨κ, hκ, hne⟩ := sI a b ha hb hab
    refine ⟨(I.nodeVec (dI hp hK r0 h0 0) 4 κ).reverse, ⟨κ, hκ, (List.reverse_reverse _).symm⟩, ?_⟩
    rw [tI κ hκ a ha, tI κ hκ b hb]
    exact fun h => hne (Fin.ext h)
  apply cut_of_meet hp hK r0 h0 hk hper hcut hface
  exact meet4 hK1 hP1 hR1 hK2 hP2 hR2 (sO 0 2 (by norm_num) (by norm_num) (by norm_num))
    (sO 1 3 (by norm_num) (by norm_num) (by norm_num))
    (sI' 0 2 (by norm_num) (by norm_num) (by norm_num))
    (sI' 1 3 (by norm_num) (by norm_num) (by norm_num))
end Hub
end FCT.Map
end

-- FCT.Jordan
section
namespace FCT.Map
open Equiv Function Relation
universe u
variable {D : Type u} [DecidableEq D] [Finite D] (G : Map D) (x : ℕ → D)
def cutF : ℕ → Map D
  | 0 => G
  | i + 1 => (cutF i).stepFE (x i) (G.e (x i))
def InX (i : ℕ) (w : D) : Prop := ∃ j < i, w = x j ∨ w = G.e (x j)
variable {G x}
theorem cutF_n (i : ℕ) : (cutF G x i).n = G.n := by
  induction i with
  | zero => rfl
  | succ i ih => simp [cutF, stepFE, ih]
theorem seg_rel {R : D → D → Prop} (hR : Equivalence R) {B : D → Prop}
    (hstep : ∀ w, ¬ B w → R w (G.f w)) (s : D) :
    ∀ j, (∀ l < j, ¬ B ((⇑G.f)^[l] s)) → R s ((⇑G.f)^[j] s)
  | 0, _ => hR.refl _
  | j + 1, h => by
    rw [iterate_succ_apply']
    exact hR.trans (seg_rel hR hstep s j (fun l hl => h l (by omega))) (hstep _ (h j (by omega)))
open Classical in
theorem firstHit {B : D → Prop} {u v : D} (_hu : B u) (hv : B v) (huv : u ≠ v)
    (hs : G.f.SameCycle u v) (hB : ∀ w, B w → G.f.SameCycle u w → w = u ∨ w = v) :
    ∃ j, (⇑G.f)^[j] (G.f u) = v ∧ ∀ l < j, ¬ B ((⇑G.f)^[l] (G.f u)) := by
  obtain ⟨m, hm⟩ := hs.exists_nat_pow_eq
  rw [← iter_eq_pow] at hm
  have hm' : (⇑G.f)^[m + (minimalPeriod G.f u - 1)] (G.f u) = v := by
    rw [← iterate_succ_apply, show (m + (minimalPeriod G.f u - 1)).succ = m + minimalPeriod G.f u by
      have := periodic_pos G.f u; omega, iterate_add_apply, iterate_minimalPeriod, hm]
  have ex : ∃ l, B ((⇑G.f)^[l] (G.f u)) := ⟨_, hm' ▸ hv⟩
  set j := Nat.find ex
  have hj := Nat.find_spec ex
  have hmin : ∀ l < j, ¬ B ((⇑G.f)^[l] (G.f u)) := fun l hl => Nat.find_min ex hl
  have hsc : G.f.SameCycle u ((⇑G.f)^[j] (G.f u)) := by
    rw [← iterate_succ_apply]; exact sameCycle_iter _ _ _
  refine ⟨j, ?_, hmin⟩
  rcases hB _ hj hsc with h | h
  · exfalso
    have hper : (⇑G.f)^[j + 1] u = u := by rw [iterate_succ_apply]; exact h
    have hv' : (⇑G.f)^[m % (j + 1)] u = v := by
      have hP : IsPeriodicPt G.f (j + 1) u := hper
      rw [hP.iterate_mod_apply, hm]
    rcases Nat.eq_zero_or_pos (m % (j + 1)) with h0 | h0
    · rw [h0] at hv'; exact huv hv'
    · have hl : m % (j + 1) - 1 < j := by have := Nat.mod_lt m (show j + 1 > 0 by omega); omega
      apply hmin _ hl
      rw [← iterate_succ_apply, show (m % (j + 1) - 1).succ = m % (j + 1) by omega, hv']
      exact hv
  · exact h
section Ring
variable (hp : G.Plain) {k : ℕ}
  (hX : ∀ i j, i < k → j < k → (x i = x j ∨ x i = G.e (x j)) → i = j)
include hp hX in
theorem inX_succ {i : ℕ} (hi : i < k) (w : D) :
    G.InX x (i + 1) w ↔ G.InX x i w ∨ w = x i ∨ w = G.e (x i) := by
  constructor
  · rintro ⟨j, hj, h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact Or.inl ⟨j, hj, h⟩
    · exact Or.inr h
  · rintro (⟨j, hj, h⟩ | h)
    · exact ⟨j, by omega, h⟩
    · exact ⟨i, by omega, h⟩
include hp hX in
theorem not_inX_self {i : ℕ} (hi : i < k) : ¬ G.InX x i (x i) ∧ ¬ G.InX x i (G.e (x i)) := by
  refine ⟨fun ⟨j, hj, h⟩ => ?_, fun ⟨j, hj, h⟩ => ?_⟩
  · have := hX i j hi (by omega) h; omega
  · rcases h with h | h
    · have := hX j i (by omega) hi (Or.inr h.symm); omega
    · have : x i = x j := by rw [← (hp (x i)).1, h, (hp (x j)).1]
      have := hX i j hi (by omega) (Or.inl this); omega
open Classical in
include hp hX in
theorem cutF_e (i : ℕ) (hi : i ≤ k) (w : D) :
    (cutF G x i).e w = if G.InX x i w then w else G.e w := by
  classical
  induction i generalizing w with
  | zero => simp [cutF, InX]
  | succ i ih =>
    have hik : i < k := by omega
    obtain ⟨n1, n2⟩ := not_inX_self hp hX hik
    show (swap (x i) (G.e (x i)) * (cutF G x i).e) w = _
    rw [Perm.mul_apply, ih (by omega)]
    have hne : x i ≠ G.e (x i) := Ne.symm (hp _).2
    by_cases h1 : G.InX x i w
    · have a1 : w ≠ x i := fun h => n1 (h ▸ h1)
      have a2 : w ≠ G.e (x i) := fun h => n2 (h ▸ h1)
      rw [if_pos h1, swap_apply_of_ne_of_ne a1 a2, if_pos ((inX_succ hp hX hik w).2 (Or.inl h1))]
    · rw [if_neg h1]
      by_cases h2 : w = x i
      · subst h2
        rw [swap_apply_right, if_pos ((inX_succ hp hX hik _).2 (Or.inr (Or.inl rfl)))]
      by_cases h3 : w = G.e (x i)
      · subst h3
        rw [(hp _).1, swap_apply_left, if_pos ((inX_succ hp hX hik _).2 (Or.inr (Or.inr rfl)))]
      · rw [if_neg (fun h => ((inX_succ hp hX hik w).1 h).elim h1 (fun h' => h'.elim h2 h3))]
        apply swap_apply_of_ne_of_ne
        · intro h; apply h3; rw [← h, (hp w).1]
        · intro h; apply h2; rw [← (hp w).1, h, (hp _).1]
open Classical in
include hp hX in
theorem cutF_f (i : ℕ) (hi : i ≤ k) (w : D) :
    (cutF G x i).f w = if G.InX x i w then G.f (G.e w) else G.f w := by
  classical
  induction i generalizing w with
  | zero => simp [cutF, InX]
  | succ i ih =>
    have hik : i < k := by omega
    obtain ⟨n1, n2⟩ := not_inX_self hp hX hik
    show ((cutF G x i).f * swap (x i) (G.e (x i))) w = _
    rw [Perm.mul_apply]
    by_cases h2 : w = x i
    · subst h2
      rw [swap_apply_left, ih (by omega), if_neg n2,
        if_pos ((inX_succ hp hX hik _).2 (Or.inr (Or.inl rfl)))]
    by_cases h3 : w = G.e (x i)
    · subst h3
      rw [swap_apply_right, ih (by omega), if_neg n1, (hp _).1,
        if_pos ((inX_succ hp hX hik _).2 (Or.inr (Or.inr rfl)))]
    rw [swap_apply_of_ne_of_ne h2 h3, ih (by omega)]
    by_cases h1 : G.InX x i w
    · rw [if_pos h1, if_pos ((inX_succ hp hX hik w).2 (Or.inl h1))]
    · rw [if_neg h1, if_neg (fun h => ((inX_succ hp hX hik w).1 h).elim h1 (fun h' => h'.elim h2 h3))]
open Classical in
include hp hX in
theorem cutF_e_x {i : ℕ} (hi : i < k) : (cutF G x i).e (x i) = G.e (x i) := by
  rw [cutF_e hp hX i hi.le, if_neg (not_inX_self hp hX hi).1]
include hp hX in
theorem cutF_orbits_e (i : ℕ) (hi : i ≤ k) : orbits (cutF G x i).e = orbits G.e + i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hik : i < k := by omega
    show orbits (swap (x i) (G.e (x i)) * (cutF G x i).e) = _
    rw [orbits_eq, ncyc_swapL_split _ _ _ (Ne.symm (hp _).2) ⟨1, by simp [cutF_e_x hp hX hik]⟩,
      ← orbits_eq, ih (by omega)]
    ring
include hp in
theorem cutF_orbits_f_step (i : ℕ) :
    orbits (cutF G x i).f ≤ orbits (cutF G x (i + 1)).f + 1 := by
  show orbits (cutF G x i).f ≤ orbits ((cutF G x i).f * swap (x i) (G.e (x i))) + 1
  rw [orbits_eq, orbits_eq]
  by_cases h : (cutF G x i).f.SameCycle (x i) (G.e (x i))
  · have := ncyc_swapR_split (cutF G x i).f (x i) (G.e (x i)) (Ne.symm (hp _).2) h
    unfold swapR at this; omega
  · have := ncyc_swapR_merge (cutF G x i).f (x i) (G.e (x i)) h
    unfold swapR at this; omega
include hp in
theorem cutF_orbits_f (i : ℕ) : orbits G.f ≤ orbits (cutF G x i).f + i := by
  induction i with
  | zero => simp [cutF]
  | succ i ih => have := cutF_orbits_f_step (x := x) hp i; omega
include hp hX in
theorem cutF_more_comp (hP : G.Planar) (hk : 0 < k)
    (hlast : (cutF G x (k - 1)).f.SameCycle (x (k - 1)) (G.e (x (k - 1)))) :
    G.components < (cutF G x k).components := by
  have hE := cutF_orbits_e hp hX k le_rfl
  have hN : orbits (cutF G x k).n = orbits G.n := by rw [cutF_n]
  have hF1 := cutF_orbits_f (x := x) hp (k - 1)
  have hF2 : orbits (cutF G x k).f = orbits (cutF G x (k - 1)).f + 1 := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    show orbits ((cutF G x k').f * swap (x k') (G.e (x k'))) = _
    rw [orbits_eq, orbits_eq]
    have := ncyc_swapR_split (cutF G x k').f (x k') (G.e (x k')) (Ne.symm (hp _).2) hlast
    unfold swapR at this; simpa using this
  have hEu := (cutF G x k).euler_le
  unfold Planar at hP
  omega
end Ring
omit [DecidableEq D] in
theorem sameCycle_of_agree' (σ σ' : Perm D) (a : D) (h : ∀ z, σ.SameCycle a z → σ' z = σ z)
    {w : D} (hw : σ'.SameCycle a w) : σ.SameCycle a w := by
  obtain ⟨m, hm⟩ := hw.exists_nat_pow_eq
  rw [← hm, ← iter_eq_pow,
    iter_agree σ σ' a m (fun i _ => h _ (sameCycle_iter σ i a)) m le_rfl]
  exact sameCycle_iter σ m a
section Faces
variable (hp : G.Plain) {k : ℕ} (hk2 : 2 ≤ k)
  (hX : ∀ i j, i < k → j < k → (x i = x j ∨ x i = G.e (x j)) → i = j)
  (hF : ∀ i j, i < k → j < k → G.f.SameCycle (x i) (x j) → i = j)
  (hR : ∀ i, i < k → G.f.SameCycle (G.e (x i)) (x ((i + 1) % k)))
include hR in
theorem ex_face {i : ℕ} (hi : i + 1 < k) : G.f.SameCycle (G.e (x i)) (x (i + 1)) := by
  have := hR i (by omega); rwa [Nat.mod_eq_of_lt hi] at this
include hp hX hF hR in
theorem cutF_f_face {j i : ℕ} (hj : j ≤ k) (hji : j < i) (hi : i < k) {w : D}
    (hw : G.f.SameCycle (x i) w) : (cutF G x j).f w = G.f w := by
  classical
  rw [cutF_f hp hX j hj]
  rw [if_neg]
  rintro ⟨l, hl, h | h⟩
  · subst h; have := hF i l hi (by omega) hw; omega
  · subst h
    have h1 := ex_face hR (i := l) (by omega)
    have := hF i (l + 1) hi (by omega) (hw.trans h1); omega
include hp hk2 hX hF hR in
theorem cutF_merged {j : ℕ} (hj1 : 1 ≤ j) (hjk : j < k) :
    ∀ i ≤ j, ∀ w, G.f.SameCycle (x i) w → (cutF G x j).f.SameCycle (x 0) w := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hjk' : j < k := by omega
    have hsep : ¬ (cutF G x j).f.SameCycle (x j) (G.e (x j)) := by
      intro h
      have h2 := sameCycle_of_agree' G.f (cutF G x j).f (G.e (x j))
        (fun z hz => cutF_f_face hp hX hF hR (j := j) (i := j + 1) (by omega) (by omega) (by omega)
          ((ex_face hR (i := j) (by omega)).symm.trans hz)) h.symm
      have := hF j (j + 1) (by omega) (by omega) ((ex_face hR (i := j) (by omega)).symm.trans h2).symm
      omega
    have hJ := sameCycle_swapR_iff_join (cutF G x j).f (x j) (G.e (x j)) hsep
    intro i hi w hw
    show (swapR (cutF G x j).f (x j) (G.e (x j))).SameCycle (x 0) w
    rw [hJ]
    have hx0 : (cutF G x j).f.SameCycle (x 0) (x j) := by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · exact Perm.SameCycle.refl _ _
      · exact ih hj0 hjk' j le_rfl _ (Perm.SameCycle.refl _ _)
    rcases Nat.lt_or_eq_of_le hi with hi | rfl
    ·
      left
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · have : i = 0 := by omega
        subst this; simp at hi ⊢
        exact sameCycle_of_agree G.f (cutF G x 0).f (x 0) (fun z _ => rfl) hw
      · exact ih hj0 hjk' i (by omega) w hw
    ·
      right; left
      refine ⟨hx0, ?_⟩
      exact sameCycle_of_agree G.f (cutF G x j).f (G.e (x j))
        (fun z hz => cutF_f_face hp hX hF hR (j := j) (i := j + 1) (by omega) (by omega) hjk
          ((ex_face hR (i := j) (by omega)).symm.trans hz))
        ((ex_face hR (i := j) (by omega)).trans hw)
include hp hk2 hX hF hR in
theorem cutF_hlast : (cutF G x (k - 1)).f.SameCycle (x (k - 1)) (G.e (x (k - 1))) := by
  have hM := cutF_merged hp hk2 hX hF hR (j := k - 1) (by omega) (by omega)
  have a := hM (k - 1) le_rfl _ (Perm.SameCycle.refl _ _)
  have h0 := hR (k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega, Nat.mod_self] at h0
  have b := hM 0 (by omega) _ h0.symm
  exact a.symm.trans b
include hp hk2 hX hF hR in
theorem ring_disconnects (hP : G.Planar) : G.components < (cutF G x k).components :=
  cutF_more_comp hp hX hP (by omega) (cutF_hlast hp hk2 hX hF hR)
omit [DecidableEq D] in
theorem components_le_of_conn (M M' : Map D) (h : ∀ a b, M.Conn a b → M'.Conn a b) :
    M'.components ≤ M.components := by
  unfold components
  apply Nat.card_le_card_of_surjective
    (Quotient.map (sa := ⟨EqvGen M.Link, EqvGen.is_equivalence _⟩)
      (sb := ⟨EqvGen M'.Link, EqvGen.is_equivalence _⟩) id (fun a b hab => h a b hab))
  intro q
  induction q using Quotient.inductionOn with
  | h a => exact ⟨Quotient.mk _ a, rfl⟩
include hR hF in
theorem bad_face {i : ℕ} (hi : i + 1 < k) {w : D} (hw : G.InX x k w)
    (hs : G.f.SameCycle (x (i + 1)) w) : w = x (i + 1) ∨ w = G.e (x i) := by
  obtain ⟨l, hl, h | h⟩ := hw
  · subst h; left; rw [hF (i + 1) l hi hl hs]
  · subst h; right
    have h1 := hR l hl
    rcases Nat.lt_or_eq_of_le (show l + 1 ≤ k by omega) with h2 | h2
    · rw [Nat.mod_eq_of_lt h2] at h1
      have := hF (i + 1) (l + 1) hi h2 (hs.trans h1); rw [show l = i by omega]
    · rw [h2, Nat.mod_self] at h1
      have := hF (i + 1) 0 hi (by omega) (hs.trans h1); omega
theorem cut_step (hp : G.Plain) (hX : ∀ i j, i < k → j < k → (x i = x j ∨ x i = G.e (x j)) → i = j)
    (w : D) (hw : ¬ G.InX x k w) : (cutF G x k).Conn w (G.f w) := by
  classical
  have := cutF_f hp hX k le_rfl w; rw [if_neg hw] at this
  rw [← this]; exact EqvGen.rel _ _ (Or.inr (Or.inr rfl))
include hp hX hF hR in
theorem conn_x_succ {i : ℕ} (hi : i + 1 < k) : (cutF G x k).Conn (x i) (x (i + 1)) := by
  classical
  have hb : ∀ {l}, l < k → G.InX x k (x l) ∧ G.InX x k (G.e (x l)) :=
    fun {l} hl => ⟨⟨l, hl, Or.inl rfl⟩, ⟨l, hl, Or.inr rfl⟩⟩
  have hne : G.e (x i) ≠ x (i + 1) := fun h => by
    have := hX (i + 1) i hi (by omega) (Or.inr h.symm); omega
  obtain ⟨j, hj, hmin⟩ := firstHit (B := G.InX x k) (hb (by omega : i < k)).2 (hb hi).1 hne
    (ex_face hR hi) (fun w hw hs => (bad_face hF hR hi hw ((ex_face hR hi).symm.trans hs)).symm)
  have hS : Equivalence (cutF G x k).Conn := EqvGen.is_equivalence _
  have h1 := seg_rel hS (cut_step hp hX) _ j hmin
  rw [hj] at h1
  have h0 : (cutF G x k).Conn (x i) (G.f (G.e (x i))) := by
    have := cutF_f hp hX k le_rfl (x i); rw [if_pos (hb (by omega)).1] at this
    rw [← this]; exact EqvGen.rel _ _ (Or.inr (Or.inr rfl))
  exact hS.trans h0 h1
include hp hX hF hR in
theorem conn_ex_succ {i : ℕ} (hi : i + 1 < k) :
    (cutF G x k).Conn (G.e (x (i + 1))) (G.e (x i)) := by
  classical
  have hb : ∀ {l}, l < k → G.InX x k (x l) ∧ G.InX x k (G.e (x l)) :=
    fun {l} hl => ⟨⟨l, hl, Or.inl rfl⟩, ⟨l, hl, Or.inr rfl⟩⟩
  have hne : x (i + 1) ≠ G.e (x i) := fun h => by
    have := hX (i + 1) i hi (by omega) (Or.inr h); omega
  obtain ⟨j, hj, hmin⟩ := firstHit (B := G.InX x k) (hb hi).1 (hb (by omega : i < k)).2 hne
    (ex_face hR hi).symm (fun w hw hs => bad_face hF hR hi hw hs)
  have hS : Equivalence (cutF G x k).Conn := EqvGen.is_equivalence _
  have h1 := seg_rel hS (cut_step hp hX) _ j hmin
  rw [hj] at h1
  have h0 : (cutF G x k).Conn (G.e (x (i + 1))) (G.f (x (i + 1))) := by
    have := cutF_f hp hX k le_rfl (G.e (x (i + 1)))
    rw [if_pos (hb hi).2, (hp _).1] at this
    rw [← this]; exact EqvGen.rel _ _ (Or.inr (Or.inr rfl))
  exact hS.trans h0 h1
include hp hX hF hR in
theorem conn_x0 {i : ℕ} (hi : i < k) :
    (cutF G x k).Conn (x 0) (x i) ∧ (cutF G x k).Conn (G.e (x 0)) (G.e (x i)) := by
  have hS : Equivalence (cutF G x k).Conn := EqvGen.is_equivalence _
  induction i with
  | zero => exact ⟨hS.refl _, hS.refl _⟩
  | succ i ih =>
    obtain ⟨a, b⟩ := ih (by omega)
    exact ⟨hS.trans a (conn_x_succ hp hX hF hR hi),
      hS.trans b (hS.symm (conn_ex_succ hp hX hF hR hi))⟩
include hp hk2 hX hF hR in
theorem ring_separates (hP : G.Planar) : ¬ (cutF G x k).Conn (x 0) (G.e (x 0)) := by
  classical
  intro hc
  have hS : Equivalence (cutF G x k).Conn := EqvGen.is_equivalence _
  have bad : ∀ w, G.InX x k w → (cutF G x k).Conn (x 0) w := by
    rintro w ⟨l, hl, h | h⟩ <;> subst h
    · exact (conn_x0 hp hX hF hR hl).1
    · exact hS.trans hc (conn_x0 hp hX hF hR hl).2
  have bad_e : ∀ w, G.InX x k w → G.InX x k (G.e w) := by
    rintro w ⟨l, hl, h | h⟩ <;> subst h
    · exact ⟨l, hl, Or.inr rfl⟩
    · exact ⟨l, hl, Or.inl (hp _).1⟩
  have hle := components_le_of_conn G (cutF G x k) (fun a b hab => by
    refine eqvGen_le hS ?_ hab
    rintro a b (h | h | h) <;> subst h
    · by_cases ha : G.InX x k a
      · exact hS.trans (hS.symm (bad a ha)) (bad _ (bad_e a ha))
      · have := cutF_e hp hX k le_rfl a; rw [if_neg ha] at this
        rw [← this]; exact EqvGen.rel _ _ (Or.inl rfl)
    · rw [← cutF_n (x := x) k]; exact EqvGen.rel _ _ (Or.inr (Or.inl rfl))
    · by_cases ha : G.InX x k a
      · have he := bad_e a ha
        have := cutF_f hp hX k le_rfl (G.e a); rw [if_pos he, (hp a).1] at this
        refine hS.trans (hS.trans (hS.symm (bad a ha)) (bad _ he)) ?_
        rw [← this]; exact EqvGen.rel _ _ (Or.inr (Or.inr rfl))
      · exact cut_step hp hX a ha)
  have := ring_disconnects hp hk2 hX hF hR hP
  omega
end Faces
end FCT.Map
end

-- FCT.RingCut
section
namespace FCT.Map
open Equiv Function Relation
universe u
variable {D : Type u} [DecidableEq D] [Finite D] {G : Map D} {x : ℕ → D}
def ringSide (G : Map D) (x : ℕ → D) (k : ℕ) : D → Prop := fun w => (cutF G x k).Conn w (x 0)
theorem succ_mod_inj {k l i : ℕ} (hl : l < k) (hi : i < k) (h : (l + 1) % k = (i + 1) % k) :
    l = i := by
  rcases Nat.lt_or_eq_of_le (show l + 1 ≤ k by omega) with h1 | h1 <;>
  rcases Nat.lt_or_eq_of_le (show i + 1 ≤ k by omega) with h2 | h2
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
  · rw [Nat.mod_eq_of_lt h1, h2, Nat.mod_self] at h; omega
  · rw [Nat.mod_eq_of_lt h2, h1, Nat.mod_self] at h; omega
  · omega
section Side
variable (hp : G.Plain) {k : ℕ} (hk2 : 2 ≤ k)
  (hX : ∀ i j, i < k → j < k → (x i = x j ∨ x i = G.e (x j)) → i = j)
  (hF : ∀ i j, i < k → j < k → G.f.SameCycle (x i) (x j) → i = j)
  (hR : ∀ i, i < k → G.f.SameCycle (G.e (x i)) (x ((i + 1) % k)))
  (hP : G.Planar)
include hF hR in
theorem bad_face' {i : ℕ} (hi : i < k) {w : D} (hw : G.InX x k w)
    (hs : G.f.SameCycle (x ((i + 1) % k)) w) : w = x ((i + 1) % k) ∨ w = G.e (x i) := by
  have hk : 0 < k := by omega
  obtain ⟨l, hl, h | h⟩ := hw
  · subst h; left; rw [hF _ l (Nat.mod_lt _ hk) hl hs]
  · subst h; right
    have := hF _ _ (Nat.mod_lt _ hk) (Nat.mod_lt _ hk) (hs.trans (hR l hl))
    rw [succ_mod_inj hl hi this.symm]
theorem side_nclosed : G.NClosed (ringSide G x k) := by
  intro z
  have hS : Equivalence (cutF G x k).Conn := EqvGen.is_equivalence _
  have : (cutF G x k).Conn z (G.n z) := by
    rw [← cutF_n (x := x) k]; exact EqvGen.rel _ _ (Or.inr (Or.inl rfl))
  exact ⟨fun h => hS.trans this h, fun h => hS.trans (hS.symm this) h⟩
include hp hX hF hR in
theorem side_x {i : ℕ} (hi : i < k) : ringSide G x k (x i) :=
  (EqvGen.is_equivalence _).symm (conn_x0 hp hX hF hR hi).1
include hp hk2 hX hF hR hP in
theorem side_ex {i : ℕ} (hi : i < k) : ¬ ringSide G x k (G.e (x i)) := by
  intro h
  have hS : Equivalence (cutF G x k).Conn := EqvGen.is_equivalence _
  exact ring_separates hp hk2 hX hF hR hP
    (hS.symm (hS.trans (conn_x0 hp hX hF hR hi).2 h))
include hp hX in
theorem side_e {w : D} (hw : ¬ G.InX x k w) : ringSide G x k (G.e w) ↔ ringSide G x k w := by
  classical
  have hS : Equivalence (cutF G x k).Conn := EqvGen.is_equivalence _
  have : (cutF G x k).Conn w (G.e w) := by
    have h := cutF_e hp hX k le_rfl w; rw [if_neg hw] at h
    rw [← h]; exact EqvGen.rel _ _ (Or.inl rfl)
  exact ⟨fun h => hS.trans this h, fun h => hS.trans (hS.symm this) h⟩
include hp hk2 hX hF hR hP in
theorem side_cut_iff (s : D) : G.CutK (ringSide G x k) s ↔ ∃ m < k, s = x m := by
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hs : G.InX x k s
    · obtain ⟨l, hl, h | h⟩ := hs
      · exact ⟨l, hl, h⟩
      · subst h; exact absurd h1 (side_ex hp hk2 hX hF hR hP hl)
    · exact absurd ((side_e hp hX hs).2 h1) h2
  · rintro ⟨m, hm, rfl⟩
    exact ⟨side_x hp hX hF hR hm, side_ex hp hk2 hX hF hR hP hm⟩
include hp hk2 hX hF hR hP in
theorem outer_x {m : ℕ} (hm : m < k) : G.Outer (ringSide G x k) (x m) :=
  fun h => side_ex hp hk2 hX hF hR hP hm h.2
include hp hk2 hX hF hR hP in
theorem fr_ex {i : ℕ} (hi : i < k) :
    frPerm G.f (G.Outer (ringSide G x k)) (G.e (x i)) = x ((i + 1) % k) := by
  classical
  have hk : 0 < k := by omega
  set K := ringSide G x k
  have hS : Equivalence (cutF G x k).Conn := EqvGen.is_equivalence _
  have hb : ∀ {l}, l < k → G.InX x k (x l) ∧ G.InX x k (G.e (x l)) :=
    fun {l} hl => ⟨⟨l, hl, Or.inl rfl⟩, ⟨l, hl, Or.inr rfl⟩⟩
  have hi' := Nat.mod_lt (i + 1) hk
  have hne : G.e (x i) ≠ x ((i + 1) % k) := fun h => by
    have := hX _ i hi' hi (Or.inr h.symm)
    rcases Nat.lt_or_eq_of_le (show i + 1 ≤ k by omega) with h1 | h1
    · rw [Nat.mod_eq_of_lt h1] at this; omega
    · rw [h1, Nat.mod_self] at this; omega
  obtain ⟨j, hj, hmin⟩ := firstHit (B := G.InX x k) (hb hi).2 (hb hi').1 hne (hR i hi)
    (fun w hw hs => (bad_face' hF hR hi hw ((hR i hi).symm.trans hs)).symm)
  have hstart : K (G.f (G.e (x i))) := by
    have := cutF_f hp hX k le_rfl (x i); rw [if_pos (hb hi).1] at this
    have h1 : (cutF G x k).Conn (x i) (G.f (G.e (x i))) := by
      rw [← this]; exact EqvGen.rel _ _ (Or.inr (Or.inr rfl))
    exact hS.trans (hS.symm h1) (side_x hp hX hF hR hi)
  apply frPerm_eq _ _ (fun h => side_ex hp hk2 hX hF hR hP hi h.1)
  refine ⟨j + 1, by omega, by rw [iterate_succ_apply, hj], outer_x hp hk2 hX hF hR hP hi', ?_⟩
  intro l hl0 hl
  obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
  rw [iterate_succ_apply]
  have hl' : l' < j := by omega
  have hw := hmin l' hl'
  have hK : K ((⇑G.f)^[l'] (G.f (G.e (x i)))) :=
    hS.trans (hS.symm (seg_rel hS (cut_step hp hX) _ l' (fun m hm => hmin m (by omega)))) hstart
  exact fun h => h ⟨hK, (side_e hp hX hw).2 hK⟩
include hp hk2 hX hF hR hP in
theorem shrink_n_x {i : ℕ} (hi : i < k) (y : {z // G.Outer (ringSide G x k) z})
    (hy : y.1 = x ((i + 1) % k)) : ((G.shrink (G.Outer (ringSide G x k))).n y).1 = x i := by
  have h1 := ordO hp (ringSide G x k) y
  rw [hy, ← fr_ex hp hk2 hX hF hR hP hi] at h1
  exact G.e.injective ((frPerm G.f _).injective h1)
include hp hk2 hX hF hR hP in
theorem rd_x (j : ℕ) (hj : j ≤ k) :
    ((G.shrink (G.Outer (ringSide G x k))).rd ⟨x 0, outer_x hp hk2 hX hF hR hP (by omega)⟩ j).1 =
      x (if j = 0 then 0 else k - j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    unfold rd at ih ⊢
    rw [iterate_succ_apply']
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · apply shrink_n_x hp hk2 hX hF hR hP (i := k - 1) (by omega)
      rw [ih (by omega), show k - 1 + 1 = k by omega, Nat.mod_self]; rfl
    · rw [if_neg (by omega)]
      apply shrink_n_x hp hk2 hX hF hR hP (i := k - (j + 1)) (by omega)
      rw [ih (by omega), if_neg (by omega), show k - (j + 1) + 1 = k - j by omega,
        Nat.mod_eq_of_lt (by omega)]
include hp hk2 hX hF hR hP in
theorem ring_hper :
    minimalPeriod (G.shrink (G.Outer (ringSide G x k))).n
      ⟨x 0, outer_x hp hk2 hX hF hR hP (by omega)⟩ = k := by
  set O := G.shrink (G.Outer (ringSide G x k))
  set r0 : {z // G.Outer (ringSide G x k) z} := ⟨x 0, outer_x hp hk2 hX hF hR hP (by omega)⟩
  have hrd := rd_x hp hk2 hX hF hR hP (k := k)
  have hpk : IsPeriodicPt O.n k r0 := by
    apply Subtype.ext
    have := hrd k le_rfl; unfold rd at this
    rw [this, if_neg (by omega), Nat.sub_self]
  apply le_antisymm (hpk.minimalPeriod_le (by omega))
  by_contra hlt
  push Not at hlt
  have hpos := periodic_pos O.n r0
  have h1 : (⇑O.n)^[minimalPeriod O.n r0] r0 = r0 := iterate_minimalPeriod
  have h2 := hrd _ hlt.le; unfold rd at h2
  rw [h1, if_neg (by omega)] at h2
  have := hX _ 0 (by omega) (by omega) (Or.inl h2.symm); omega
include hp hk2 hX hF hR hP in
theorem ring_hcut (s : D) (hs : G.CutK (ringSide G x k) s) :
    ∃ i < k, s = ((G.shrink (G.Outer (ringSide G x k))).rd
      ⟨x 0, outer_x hp hk2 hX hF hR hP (by omega)⟩ i).1 := by
  obtain ⟨m, hm, rfl⟩ := (side_cut_iff hp hk2 hX hF hR hP s).1 hs
  by_cases h0 : m = 0
  · subst h0; exact ⟨0, by omega, rfl⟩
  · refine ⟨k - m, by omega, ?_⟩
    rw [rd_x hp hk2 hX hF hR hP _ (by omega), if_neg (by omega), show k - (k - m) = m by omega]
include hp hk2 hX hF hR hP in
theorem ring_hface (i m : ℕ) (hi : i < k) (hm : m < k)
    (h : G.f.SameCycle ((G.shrink (G.Outer (ringSide G x k))).rd
      ⟨x 0, outer_x hp hk2 hX hF hR hP (by omega)⟩ i).1
      ((G.shrink (G.Outer (ringSide G x k))).rd
      ⟨x 0, outer_x hp hk2 hX hF hR hP (by omega)⟩ m).1) : i = m := by
  rw [rd_x hp hk2 hX hF hR hP _ hi.le, rd_x hp hk2 hX hF hR hP _ hm.le] at h
  have := hF _ _ (by split_ifs <;> omega) (by split_ifs <;> omega) h
  split_ifs at this <;> omega
include hp hk2 hX hF hR hP in
theorem ring_birkhoff (hb : G.Bridgeless) (hmin : G.MinBelow) (hk4 : k ≤ 4)
    (hin : ∃ z, ∀ i, G.Inner (ringSide G x k) ((⇑G.f)^[i] z))
    (hout : ∃ z, ∀ i, G.Inner (Kc (ringSide G x k)) ((⇑G.f)^[i] z)) : G.FourColorable := by
  have h0 : G.CutK (ringSide G x k) (x 0) := (side_cut_iff hp hk2 hX hF hR hP _).2 ⟨0, by omega, rfl⟩
  rcases Nat.lt_or_eq_of_le hk4 with h | h
  · exact cut_le3 hp side_nclosed ⟨x 0, outer_x hp hk2 hX hF hR hP (by omega)⟩ h0 (by omega)
      (ring_hper hp hk2 hX hF hR hP) (ring_hcut hp hk2 hX hF hR hP)
      (ring_hface hp hk2 hX hF hR hP) hP hb hmin (by omega) hin hout
  · exact cut_eq4 hp side_nclosed ⟨x 0, outer_x hp hk2 hX hF hR hP (by omega)⟩ h0 (by omega)
      (ring_hper hp hk2 hX hF hR hP) (ring_hcut hp hk2 hX hF hR hP)
      (ring_hface hp hk2 hX hF hR hP) hP hb hmin h hin hout
include hp hX in
theorem face_side {z : D} (hz : ∀ i, ¬ G.InX x k ((⇑G.f)^[i] z)) :
    (∀ i, G.Inner (ringSide G x k) ((⇑G.f)^[i] z)) ∨
      (∀ i, G.Inner (Kc (ringSide G x k)) ((⇑G.f)^[i] z)) := by
  have hS : Equivalence (cutF G x k).Conn := EqvGen.is_equivalence _
  have hc : ∀ i, (cutF G x k).Conn z ((⇑G.f)^[i] z) :=
    fun i => seg_rel hS (cut_step hp hX) z i (fun l _ => hz l)
  by_cases h : ringSide G x k z
  · left; intro i
    have h1 : ringSide G x k ((⇑G.f)^[i] z) := hS.trans (hS.symm (hc i)) h
    exact ⟨h1, (side_e hp hX (hz i)).2 h1⟩
  · right; intro i
    have h1 : ¬ ringSide G x k ((⇑G.f)^[i] z) := fun h' => h (hS.trans (hc i) h')
    exact ⟨h1, fun h' => h1 ((side_e hp hX (hz i)).1 h')⟩
include hk2 hR in
theorem nonring {z : D} (hz : ∀ j < k, ¬ G.f.SameCycle (x j) z) :
    ∀ i, ¬ G.InX x k ((⇑G.f)^[i] z) := by
  have hk : 0 < k := by omega
  rintro i ⟨l, hl, h | h⟩
  · exact hz l hl (by rw [← h]; exact (sameCycle_iter G.f i z).symm)
  · have h3 : G.f.SameCycle (G.e (x l)) z := by rw [← h]; exact (sameCycle_iter G.f i z).symm
    exact hz _ (Nat.mod_lt _ hk) ((hR l hl).symm.trans h3)
include hp hk2 hX hF hR hP in
theorem whole_K {i : ℕ} (hi : i < k) (hw : ¬ G.InX x k (G.f (G.e (x i))))
    (hz : ∀ j < k, ¬ G.f.SameCycle (x j) (G.e (G.f (G.e (x i))))) :
    ∃ z, ∀ m, G.Inner (ringSide G x k) ((⇑G.f)^[m] z) := by
  classical
  have hS : Equivalence (cutF G x k).Conn := EqvGen.is_equivalence _
  have hK : ringSide G x k (G.f (G.e (x i))) := by
    have := cutF_f hp hX k le_rfl (x i); rw [if_pos ⟨i, hi, Or.inl rfl⟩] at this
    have h1 : (cutF G x k).Conn (x i) (G.f (G.e (x i))) := by
      rw [← this]; exact EqvGen.rel _ _ (Or.inr (Or.inr rfl))
    exact hS.trans (hS.symm h1) (side_x hp hX hF hR hi)
  have hK2 := (side_e hp hX hw).2 hK
  refine ⟨G.e (G.f (G.e (x i))), ?_⟩
  rcases face_side hp hX (nonring hk2 hR hz) with h | h
  · exact h
  · exact absurd hK2 (h 0).1
include hp hk2 hX hF hR hP in
theorem whole_Kc {i : ℕ} (hi : i < k) (hw : ¬ G.InX x k (G.f (x i)))
    (hz : ∀ j < k, ¬ G.f.SameCycle (x j) (G.e (G.f (x i)))) :
    ∃ z, ∀ m, G.Inner (Kc (ringSide G x k)) ((⇑G.f)^[m] z) := by
  classical
  have hS : Equivalence (cutF G x k).Conn := EqvGen.is_equivalence _
  have hK : ¬ ringSide G x k (G.f (x i)) := by
    have := cutF_f hp hX k le_rfl (G.e (x i))
    rw [if_pos ⟨i, hi, Or.inr rfl⟩, (hp _).1] at this
    have h1 : (cutF G x k).Conn (G.e (x i)) (G.f (x i)) := by
      rw [← this]; exact EqvGen.rel _ _ (Or.inr (Or.inr rfl))
    exact fun h => side_ex hp hk2 hX hF hR hP hi (hS.trans h1 h)
  have hK2 : ¬ ringSide G x k (G.e (G.f (x i))) := fun h => hK ((side_e hp hX hw).1 h)
  refine ⟨G.e (G.f (x i)), ?_⟩
  rcases face_side hp hX (nonring hk2 hR hz) with h | h
  · exact absurd (h 0).1 hK2
  · exact h
end Side
end FCT.Map
end

-- FCT.Adjacent
section
namespace FCT.Map
open Equiv Function Relation
universe u
variable {D : Type u} [DecidableEq D] [Finite D] (G : Map D)
def Cubic : Prop := ∀ x, G.n (G.n (G.n x)) = x
def NoPinch : Prop := ∀ x, ¬ G.f.SameCycle x (G.n x)
variable {G}
omit [DecidableEq D] [Finite D] in
theorem ninv2 (hc : G.Cubic) (y : D) : G.n.symm (G.n.symm y) = G.n y := by
  apply G.n.injective; apply G.n.injective
  simp [hc y]
omit [DecidableEq D] [Finite D] in
theorem f_e' (y : D) : G.f (G.e y) = G.n.symm y := f_e_eq G y
omit [DecidableEq D] in
theorem sc_f (y : D) : G.f.SameCycle y (G.f y) := Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
omit [DecidableEq D] in
theorem nopinch' (hn : G.NoPinch) (y : D) : ¬ G.f.SameCycle y (G.n.symm y) := by
  intro h; exact hn (G.n.symm y) (by simpa using h.symm)
theorem one_edge (hp : G.Plain) (hP : G.Planar) (hb : G.Bridgeless) (hmin : G.MinBelow)
    (hc : G.Cubic) (hn : G.NoPinch) (hnc : ¬ G.FourColorable) {a c : D}
    (h1 : G.f.SameCycle a c) (h2 : G.f.SameCycle (G.e a) (G.e c)) : a = c := by
  classical
  by_contra hac
  set x : ℕ → D := fun i => if i = 0 then a else G.e c with hx
  have x0 : x 0 = a := rfl
  have x1 : x 1 = G.e c := rfl
  have hbr : ∀ y, ¬ G.f.SameCycle y (G.e y) := hb
  have hX : ∀ i j, i < 2 → j < 2 → (x i = x j ∨ x i = G.e (x j)) → i = j := by
    intro i j hi hj h
    interval_cases i <;> interval_cases j <;> simp only [x0, x1, (hp _).1] at h <;> try rfl
    · rcases h with h | h
      · exact absurd (h ▸ h1 : G.f.SameCycle (G.e c) c) (fun h' => hbr c h'.symm)
      · exact absurd h hac
    · rcases h with h | h
      · exact absurd (h ▸ h1 : G.f.SameCycle (G.e c) c) (fun h' => hbr c h'.symm)
      · exact absurd (G.e.injective h).symm hac
  have hF : ∀ i j, i < 2 → j < 2 → G.f.SameCycle (x i) (x j) → i = j := by
    intro i j hi hj h
    interval_cases i <;> interval_cases j <;> simp only [x0, x1] at h <;> try rfl
    · exact absurd (h1.symm.trans h) (hbr c)
    · exact absurd (h1.symm.trans h.symm) (hbr c)
  have hR : ∀ i, i < 2 → G.f.SameCycle (G.e (x i)) (x ((i + 1) % 2)) := by
    intro i hi
    interval_cases i
    · exact h2
    · simp only [x1, (hp _).1, show (1 + 1) % 2 = 0 by rfl, x0]; exact h1.symm
  apply hnc
  apply ring_birkhoff hp le_rfl hX hF hR hP hb hmin (by omega)
  ·
    have hw' : G.f (G.e a) = G.n.symm a := f_e' a
    apply whole_K hp le_rfl hX hF hR hP (i := 0) (by omega)
    · rintro ⟨l, hl, h⟩
      simp only [x0] at h ⊢
      interval_cases l <;> simp only [x0, x1, hw', (hp c).1] at h
      · rcases h with h | h
        · exact nopinch' hn a (by rw [h])
        · have : G.f a = G.n a := by
            calc G.f a = G.f (G.e (G.e a)) := by rw [(hp a).1]
            _ = G.n.symm (G.e a) := f_e' _
            _ = G.n.symm (G.n.symm a) := by rw [← h]
            _ = G.n a := ninv2 hc a
          exact hn a (by rw [← this]; exact sc_f a)
      · rcases h with h | h
        · have : G.f c = G.n a := by
            calc G.f c = G.f (G.e (G.e c)) := by rw [(hp c).1]
            _ = G.n.symm (G.e c) := f_e' _
            _ = G.n.symm (G.n.symm a) := by rw [← h]
            _ = G.n a := ninv2 hc a
          exact hn a (h1.trans (by rw [← this]; exact sc_f c))
        · exact nopinch' hn a (by rw [h]; exact h1)
    · intro j hj h
      have hfe : G.f (G.e (G.f (G.e a))) = G.n a := by rw [f_e', f_e', ninv2 hc]
      interval_cases j <;> simp only [x0, x1] at h
      · exact hn a (h.trans (by rw [← hfe]; exact sc_f _))
      · exact hbr _ (((sc_f (G.e a)).symm.trans h2).trans h)
  ·
    have hw' : G.f a = G.n.symm (G.e a) := by rw [← f_e', (hp a).1]
    have nn : ∀ y, G.n (G.n y) = G.n.symm y := fun y => by rw [← ninv2 hc]; simp
    apply whole_Kc hp le_rfl hX hF hR hP (i := 0) (by omega)
    · rintro ⟨l, hl, h⟩
      simp only [x0] at h ⊢
      interval_cases l <;> simp only [x0, x1, (hp c).1] at h
      · rcases h with h | h
        · have h3 : G.e a = G.n a := by
            have := congrArg G.n (hw'.symm.trans h); simpa using this
          have h4 : G.f (G.e a) = G.n (G.e a) := by rw [f_e', h3, nn]
          exact hn _ (by rw [← h4]; exact sc_f (G.e a))
        · exact hbr a (by rw [← h]; exact sc_f a)
      · rcases h with h | h
        · exact hbr c (h1.symm.trans (by rw [← h]; exact sc_f a))
        · have h4 : G.f (G.e c) = G.n (G.e a) := by rw [f_e', ← h, hw', ninv2 hc]
          exact hn _ (h2.trans (by rw [← h4]; exact sc_f _))
    · intro j hj h
      have hfe : G.f (G.e (G.f a)) = G.n (G.e a) := by rw [f_e', hw', ninv2 hc]
      interval_cases j <;> simp only [x0, x1] at h
      · exact hbr (G.f a) ((sc_f a).symm.trans h)
      · exact hn _ (h2.trans (h.trans (by rw [← hfe]; exact sc_f _)))
end FCT.Map
end

-- FCT.Pinch
section
namespace FCT.Map
open Equiv Function Relation
universe u
variable {D : Type u} [DecidableEq D] [Finite D] {G : Map D}
theorem two_faces (hb : G.Bridgeless) (z : D) : 2 ≤ orbits G.f := by
  by_contra h
  push Not at h
  have hs : Subsingleton (Quotient (Perm.SameCycle.setoid G.f)) := by
    rw [← Finite.card_le_one_iff_subsingleton]; unfold orbits at h; omega
  exact hb z (Quotient.exact (hs.elim (Quotient.mk _ z) (Quotient.mk _ (G.e z))))
theorem plain_restrict {P : D → Prop} (hp : G.Plain) (h : G.Invariant P) : (G.restrict h).Plain := by
  intro z
  exact ⟨Subtype.ext (hp z.1).1, fun h' => (hp z.1).2 (congrArg Subtype.val h')⟩
theorem pinch (hp : G.Plain) (hP : G.Planar) (hb : G.Bridgeless) (hmin : G.MinBelow) {a b : D}
    (hab : a ≠ b) (hn : G.n.SameCycle a b) (hf : G.f.SameCycle a b) : G.FourColorable := by
  classical
  set M := G.stepNF a b with hM
  have hd0 : G.defect = 0 := (planar_iff_defect G).1 hP
  have hsep : ¬ M.Conn a b := fun hc => by
    have := defect_stepNF_ss G a b hab hn hf hc; omega
  have hfM : orbits M.f = orbits G.f + 1 := by
    rw [hM, stepNF_f, orbits_eq, orbits_eq]; exact ncyc_swapL_split _ _ _ hab hf
  have hnM : orbits M.n = orbits G.n + 1 := by
    rw [hM, stepNF_n, orbits_eq, orbits_eq]
    have := ncyc_swapR_split G.n a b hab hn; unfold swapR at this; exact this
  have hcM := (comp_stepNF_le G a b (G.conn_of_sameCycle_f hf)).2
  have hdM : M.defect = 0 := by
    have d1 := G.defect_add; have d2 := M.defect_add
    rw [hM, stepNF_e] at d2; rw [← hM] at d2 hcM
    omega
  set P : D → Prop := fun z => M.Conn z a with hPdef
  have hS : Equivalence M.Conn := EqvGen.is_equivalence _
  have hInv : M.Invariant P := by
    refine ⟨fun z => ?_, fun z => ?_, fun z => ?_⟩
    · have l : M.Conn z (M.e z) := EqvGen.rel _ _ (Or.inl rfl)
      exact ⟨fun h => hS.trans l h, fun h => hS.trans (hS.symm l) h⟩
    · have l : M.Conn z (M.n z) := EqvGen.rel _ _ (Or.inr (Or.inl rfl))
      exact ⟨fun h => hS.trans l h, fun h => hS.trans (hS.symm l) h⟩
    · have l : M.Conn z (M.f z) := EqvGen.rel _ _ (Or.inr (Or.inr rfl))
      exact ⟨fun h => hS.trans l h, fun h => hS.trans (hS.symm l) h⟩
  have hds := M.defect_split hInv
  have hor := (M.orbits_split hInv).2.2
  have hpM : M.Plain := hp
  have hbM : M.Bridgeless := fun z h => hb z (by
    rw [hM, stepNF_f] at h; exact sameCycle_of_swapL_split _ _ _ hab hf h)
  have hbr : ∀ {Q : D → Prop} (hQ : M.Invariant Q), (M.restrict hQ).Bridgeless :=
    fun hQ z h => hbM z.1 ((Perm.sameCycle_subtypePerm (h := hQ.f)).1 h)
  have h1f := two_faces (hbr hInv) ⟨a, hS.refl a⟩
  have h2f := two_faces (hbr hInv.compl) ⟨b, fun h => hsep (hS.symm h)⟩
  obtain ⟨κ1, hκ1⟩ := hmin _ (M.restrict hInv) ((planar_iff_defect _).2 (by omega)) (plain_restrict hpM hInv)
    (hbr hInv) (by omega)
  obtain ⟨κ2, hκ2⟩ := hmin _ (M.restrict hInv.compl) ((planar_iff_defect _).2 (by omega)) (plain_restrict hpM hInv.compl)
    (hbr hInv.compl) (by omega)
  set δ := κ1 ⟨a, hS.refl a⟩ ^^^ κ2 ⟨b, fun h => hsep (hS.symm h)⟩
  let c : D → Fin 4 := fun z => if h : P z then κ1 ⟨z, h⟩ else κ2 ⟨z, h⟩ ^^^ δ
  have cf : ∀ z, c (M.f z) = c z := by
    intro z
    by_cases h : P z
    · have h' : P (M.f z) := (hInv.f z).2 h
      simp only [c, dif_pos h, dif_pos h']
      exact (hκ1 ⟨z, h⟩).1
    · have h' : ¬ P (M.f z) := fun h2 => h ((hInv.f z).1 h2)
      simp only [c, dif_neg h, dif_neg h']
      rw [show (⟨M.f z, h'⟩ : {z // ¬ P z}) = (M.restrict hInv.compl).f ⟨z, h⟩ from rfl, (hκ2 ⟨z, h⟩).1]
  have ce : ∀ z, c (M.e z) ≠ c z := by
    intro z
    by_cases h : P z
    · have h' : P (M.e z) := (hInv.e z).2 h
      simp only [c, dif_pos h, dif_pos h']
      exact (hκ1 ⟨z, h⟩).2
    · have h' : ¬ P (M.e z) := fun h2 => h ((hInv.e z).1 h2)
      simp only [c, dif_neg h, dif_neg h']
      intro he
      have xc : ∀ p q r : Fin 4, p ^^^ r = q ^^^ r → p = q := by decide
      exact (hκ2 ⟨z, h⟩).2 (xc _ _ _ he)
  have cab : c a = c b := by
    have hb' : ¬ P b := fun h => hsep (hS.symm h)
    have xq : ∀ p q : Fin 4, p = q ^^^ (p ^^^ q) := by decide
    simp only [c, dif_neg hb']
    rw [dif_pos (hS.refl a)]
    exact xq _ _
  refine ⟨c, fun z => ⟨?_, ?_⟩⟩
  ·
    have : G.f z = swap a b (M.f z) := by
      rw [hM, stepNF_f, Perm.mul_apply, swap_apply_self]
    rw [this, ← cf z]
    by_cases h1 : M.f z = a
    · rw [h1, swap_apply_left, cab]
    by_cases h2 : M.f z = b
    · rw [h2, swap_apply_right, cab]
    rw [swap_apply_of_ne_of_ne h1 h2]
  · exact ce z
end FCT.Map
end

-- FCT.Cubic
section
namespace FCT
open Equiv Function Relation
universe u
variable {D : Type u} [DecidableEq D] [Finite D]
namespace Map
variable {G : Map D}
def Bad (M : Map D) (z : D) : Prop := M.n (M.n (M.n z)) ≠ z
noncomputable def bad (M : Map D) : ℕ := Nat.card {z // M.Bad z}
theorem faces_shrink_le (M : Map D) (K : D → Prop) [DecidablePred K] : orbits (M.shrink K).f ≤ orbits M.f := by
  classical
  have : Fintype D := Fintype.ofFinite D
  rcases isEmpty_or_nonempty D with hD | ⟨⟨z⟩⟩
  · have : orbits (M.shrink K).f = 0 := by
      unfold orbits; have : IsEmpty {x // K x} := ⟨fun x => hD.elim x.1⟩
      rw [Nat.card_eq_zero]; left; exact ⟨fun q => Quotient.inductionOn q fun x => hD.elim x.1⟩
    omega
  set S : Finset D := Finset.univ.filter (fun y => ¬ K y)
  have hKS : (fun y => y ∉ S) = K := by funext y; simp [S]
  have h1 := (ncyc_frPerm_finset M.f z S).1
  rw [hKS] at h1
  have hinv : ∀ x, K (frPerm M.f K x) ↔ K x := frPerm_mem_iff M.f K
  have hsplit := ncyc_split (frPerm M.f K) K hinv
  have hid : ncyc ((frPerm M.f K).subtypePerm (p := fun x => ¬ K x)
      (fun x => not_congr (hinv x))) = Nat.card {x // ¬ K x} := by
    have : (frPerm M.f K).subtypePerm (p := fun x => ¬ K x) (fun x => not_congr (hinv x)) = 1 := by
      ext x; simp [frPerm_of_not M.f K x.2]
    rw [this, ncyc_one]
  have hcard : S.card = Nat.card {x // ¬ K x} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsh : orbits (M.shrink K).f = ncyc ((frPerm M.f K).subtypePerm hinv) := rfl
  rw [hsh, orbits_eq]
  omega
theorem color_of_split {M : Map D} {P : D → Prop} (h : M.Invariant P)
    (h1 : (M.restrict h).FourColorable) (h2 : (M.restrict h.compl).FourColorable) :
    M.FourColorable := by
  classical
  obtain ⟨κ1, hκ1⟩ := h1
  obtain ⟨κ2, hκ2⟩ := h2
  refine ⟨fun z => if hz : P z then κ1 ⟨z, hz⟩ else κ2 ⟨z, hz⟩, fun z => ⟨?_, ?_⟩⟩
  · by_cases hz : P z
    · have h' : P (M.f z) := (h.f z).2 hz
      simp only [dif_pos hz, dif_pos h']; exact (hκ1 ⟨z, hz⟩).1
    · have h' : ¬ P (M.f z) := fun h2 => hz ((h.f z).1 h2)
      simp only [dif_neg hz, dif_neg h']; exact (hκ2 ⟨z, hz⟩).1
  · by_cases hz : P z
    · have h' : P (M.e z) := (h.e z).2 hz
      simp only [dif_pos hz, dif_pos h']; exact (hκ1 ⟨z, hz⟩).2
    · have h' : ¬ P (M.e z) := fun h2 => hz ((h.e z).1 h2)
      simp only [dif_neg hz, dif_neg h']; exact (hκ2 ⟨z, hz⟩).2
theorem restrict_planar {M : Map D} {P : D → Prop} [DecidablePred P] (h : M.Invariant P)
    (hP : M.Planar) : (M.restrict h).Planar ∧ (M.restrict h.compl).Planar := by
  rw [planar_iff_defect] at hP ⊢; rw [planar_iff_defect]
  have := M.defect_split h; omega
theorem restrict_bridgeless {M : Map D} {P : D → Prop} (h : M.Invariant P) (hb : M.Bridgeless) :
    (M.restrict h).Bridgeless :=
  fun z hz => hb z.1 ((Perm.sameCycle_subtypePerm (h := h.f)).1 hz)
omit [DecidableEq D] [Finite D] in
theorem cube_symm (σ : Perm D) (x : D) : σ (σ (σ x)) = x ↔ σ.symm (σ.symm (σ.symm x)) = x := by
  constructor
  · intro h; conv_lhs => rw [← h]
    simp
  · intro h; conv_lhs => rw [← h]
    simp
theorem shrink_nsymm (hp : G.Plain) {K : D → Prop} (hK : G.EClosed K) (w : {z // K z}) :
    ((G.shrink K).n.symm w).1 = frPerm G.f K (G.e w.1) := by
  have h : (G.shrink K).n.symm w = (G.shrink K).f ((G.shrink K).e w) :=
    (Equiv.symm_apply_eq _).2 ((G.shrink K).nfe w).symm
  rw [h, shrink_f, shrink_e G hp hK]
theorem natCard_lt {α β : Type*} [Finite β] (g : α → β) (hg : Injective g) (b : β)
    (hb : ∀ x, g x ≠ b) : Nat.card α < Nat.card β := by
  classical
  have := Fintype.ofFinite β
  have : Finite α := Finite.of_injective g hg
  have := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_of_notMem g hg (b := b) (by rintro ⟨x, hx⟩; exact hb x hx)
section Smooth
variable (hp : G.Plain) (hb : G.Bridgeless) {u : D} (h2 : G.n (G.n u) = u) (h1 : G.n u ≠ u)
  (hloop : G.e u ≠ G.n u)
def SmK (G : Map D) (u : D) (z : D) : Prop := z ≠ G.n u ∧ z ≠ G.e (G.n u)
include hp in
theorem smK_eclosed : G.EClosed (SmK G u) := by
  intro z; unfold SmK
  constructor
  · rintro ⟨a, b⟩; exact ⟨fun h => b (by rw [h]), fun h => a (by rw [h, (hp _).1])⟩
  · rintro ⟨a, b⟩; exact ⟨fun h => b (by rw [← h, (hp _).1]), fun h => a (G.e.injective h)⟩
include hp hb h2 h1 hloop in
theorem smooth_facts :
    G.n.symm u = G.n u ∧ G.n.symm (G.n u) = u ∧ G.f (G.e u) = G.n u ∧ G.f (G.e (G.n u)) = u ∧
    SmK G u u ∧ SmK G u (G.e u) ∧ ¬ SmK G u (G.n u) ∧ ¬ SmK G u (G.e (G.n u)) ∧
    G.f (G.n u) = G.n.symm (G.e (G.n u)) ∧ SmK G u (G.n.symm (G.e (G.n u))) := by
  have nsu : G.n.symm u = G.n u := by rw [Equiv.symm_apply_eq, h2]
  have nsv : G.n.symm (G.n u) = u := by simp
  have fv : G.f (G.n u) = G.n.symm (G.e (G.n u)) := by
    rw [← f_e', (hp _).1]
  refine ⟨nsu, nsv, by rw [f_e', nsu], by rw [f_e', nsv], ⟨Ne.symm h1, ?_⟩, ⟨hloop, ?_⟩,
    fun h => h.1 rfl, fun h => h.2 rfl, fv, ⟨?_, ?_⟩⟩
  · intro h; apply hloop
    calc G.e u = G.e (G.e (G.n u)) := by rw [← h]
    _ = G.n u := (hp _).1
  · intro h; exact h1 (G.e.injective h).symm
  · intro h; apply hloop
    have : G.e (G.n u) = u := by rw [(Equiv.symm_apply_eq _).1 h, h2]
    calc G.e u = G.e (G.e (G.n u)) := by rw [this]
    _ = G.n u := (hp _).1
  · intro h; apply hb (G.n u)
    rw [show G.e (G.n u) = G.f (G.n u) by rw [fv, h]]; exact sc_f _
include hp hb h2 h1 hloop in
theorem smooth_lift {κ : {z // SmK G u z} → Fin 4} (hκ : (G.shrink (SmK G u)).Coloring κ) :
    G.FourColorable := by
  classical
  obtain ⟨nsu, nsv, feu, fev, Ku, Keu, Kv, Kev, fv, Ka1⟩ := smooth_facts hp hb h2 h1 hloop
  have hK := smK_eclosed (u := u) hp
  have Sf : ∀ (w : {z // (SmK G u) z}), ((G.shrink (SmK G u)).f w).1 = frPerm G.f (SmK G u) w.1 := fun w => rfl
  have Se : ∀ (w : {z // (SmK G u) z}), ((G.shrink (SmK G u)).e w).1 = G.e w.1 := fun w => shrink_e G hp hK w
  let κ' : D → Fin 4 := fun z => if h : (SmK G u) z then κ ⟨z, h⟩ else
    if z = G.n u then κ ⟨G.e u, Keu⟩ else κ ⟨u, Ku⟩
  have kK : ∀ z (h : (SmK G u) z), κ' z = κ ⟨z, h⟩ := fun z h => by simp only [κ', dif_pos h]
  have kv : κ' (G.n u) = κ ⟨G.e u, Keu⟩ := by simp only [κ', dif_neg Kv]; rfl
  have kev : κ' (G.e (G.n u)) = κ ⟨u, Ku⟩ := by
    have : G.e (G.n u) ≠ G.n u := (hp _).2
    simp only [κ', dif_neg Kev, if_neg this]
  have kf : ∀ (w : {z // (SmK G u) z}), κ ((G.shrink (SmK G u)).f w) = κ w := fun w => (hκ w).1
  have ke : ∀ (w : {z // (SmK G u) z}), κ ((G.shrink (SmK G u)).e w) ≠ κ w := fun w => (hκ w).2
  have fr1 : ∀ z, (SmK G u) z → (SmK G u) (G.f z) → frPerm G.f (SmK G u) z = G.f z := fun z hz h => frPerm_eq_of_mem _ _ hz h
  have fr2 : ∀ z, (SmK G u) z → ¬ (SmK G u) (G.f z) → (SmK G u) (G.f (G.f z)) → frPerm G.f (SmK G u) z = G.f (G.f z) :=
    fun z hz h1' h2' => frPerm_eq _ _ hz ⟨2, by omega, rfl, h2', fun i hi hi2 => by
      obtain rfl : i = 1 := by omega
      exact h1'⟩
  refine ⟨κ', fun z => ⟨?_, ?_⟩⟩
  · by_cases hz : (SmK G u) z
    · by_cases hfz : (SmK G u) (G.f z)
      · rw [kK z hz, kK _ hfz, ← kf ⟨z, hz⟩]; congr 1; apply Subtype.ext; rw [Sf, fr1 z hz hfz]
      · have : G.f z = G.n u ∨ G.f z = G.e (G.n u) := by
          by_contra h; push Not at h; exact hfz ⟨h.1, h.2⟩
        rcases this with h | h
        · have hz' : z = G.e u := G.f.injective (h.trans feu.symm)
          rw [h, kv, kK z hz]; congr 1; exact Subtype.ext hz'.symm
        · rw [h, kev, kK z hz, ← kf ⟨z, hz⟩]; congr 1; apply Subtype.ext
          rw [Sf, fr2 z hz hfz (by rw [h, fev]; exact Ku), h, fev]
    · have : z = G.n u ∨ z = G.e (G.n u) := by
        by_contra h; push Not at h; exact hz ⟨h.1, h.2⟩
      rcases this with rfl | rfl
      · rw [kv, fv, kK _ Ka1, ← kf ⟨G.e u, Keu⟩]; congr 1; apply Subtype.ext
        rw [Sf, fr2 _ Keu (by rw [feu]; exact Kv) (by rw [feu, fv]; exact Ka1), feu, fv]
      · rw [fev, kev, kK _ Ku]
  · by_cases hz : (SmK G u) z
    · have hez : (SmK G u) (G.e z) := (hK z).2 hz
      rw [kK z hz, kK _ hez]
      have := ke ⟨z, hz⟩
      rwa [show (G.shrink (SmK G u)).e ⟨z, hz⟩ = ⟨G.e z, hez⟩ from Subtype.ext (Se _)] at this
    · have : z = G.n u ∨ z = G.e (G.n u) := by
        by_contra h; push Not at h; exact hz ⟨h.1, h.2⟩
      have keu := ke ⟨u, Ku⟩
      rw [show (G.shrink (SmK G u)).e ⟨u, Ku⟩ = ⟨G.e u, Keu⟩ from Subtype.ext (Se _)] at keu
      rcases this with rfl | rfl
      · rw [kv, kev]; exact fun h => keu h.symm
      · rw [(hp _).1, kv, kev]; exact keu
include hp hb h2 h1 hloop in
theorem smooth_good (w : {z // SmK G u z}) (hw : ¬ G.Bad w.1) :
    ¬ (G.shrink (SmK G u)).Bad w := by
  classical
  obtain ⟨nsu, nsv, feu, fev, Ku, Keu, Kv, Kev, fv, Ka1⟩ := smooth_facts hp hb h2 h1 hloop
  have hK := smK_eclosed (u := u) hp
  have hν : ∀ w : {z // SmK G u z}, ((G.shrink (SmK G u)).n.symm w).1 =
      frPerm G.f (SmK G u) (G.e w.1) := fun w => shrink_nsymm hp hK w
  have fr1 : ∀ z, SmK G u z → SmK G u (G.f z) → frPerm G.f (SmK G u) z = G.f z :=
    fun z hz h => frPerm_eq_of_mem _ _ hz h
  have fr2 : ∀ z, SmK G u z → ¬ SmK G u (G.f z) → SmK G u (G.f (G.f z)) →
      frPerm G.f (SmK G u) z = G.f (G.f z) :=
    fun z hz h1' h2' => frPerm_eq _ _ hz ⟨2, by omega, rfl, h2', fun i hi hi2 => by
      obtain rfl : i = 1 := by omega
      exact h1'⟩
  set ν : D → D := fun z => frPerm G.f (SmK G u) (G.e z) with hνdef
  have ν1 : ∀ z, SmK G u z → SmK G u (G.n.symm z) → ν z = G.n.symm z := by
    intro z hz h; show frPerm G.f (SmK G u) (G.e z) = _
    rw [fr1 _ ((hK z).2 hz) (by rw [f_e']; exact h), f_e']
  set ev := G.e (G.n u)
  set a1 := G.n.symm ev
  set a2 := G.n.symm a1
  have νu : ν u = a1 := by
    show frPerm G.f (SmK G u) (G.e u) = a1
    rw [fr2 _ Keu (by rw [feu]; exact Kv) (by rw [feu, fv]; exact Ka1), feu, fv]
  intro hS
  apply hS
  rw [cube_symm]
  apply Subtype.ext
  rw [hν, hν, hν]
  show ν (ν (ν w.1)) = w.1
  have hz3 : G.n.symm (G.n.symm (G.n.symm w.1)) = w.1 := (cube_symm _ _).1 (not_not.1 hw)
  obtain ⟨z, Kz⟩ := w
  simp only at hz3 ⊢
  have cyc_ev : G.n.symm a2 = ev → SmK G u a2 ∧ ν a2 = u ∧ ν a1 = a2 := by
    intro h3
    have Ka2 : SmK G u a2 := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      ·
        apply hloop
        have : ev = u := by rw [← h3, h, nsv]
        calc G.e u = G.e ev := by rw [this]
        _ = G.n u := (hp _).1
      · exact Ka1.2 (by rw [h] at h3; exact h3)
    refine ⟨Ka2, ?_, ν1 _ Ka1 Ka2⟩
    show frPerm G.f (SmK G u) (G.e a2) = u
    rw [fr2 _ ((hK _).2 Ka2) (by rw [f_e', h3]; exact Kev) (by rw [f_e', h3, fev]; exact Ku),
      f_e', h3, fev]
  by_cases k1 : SmK G u (G.n.symm z)
  · by_cases k2 : SmK G u (G.n.symm (G.n.symm z))
    · rw [ν1 z Kz k1, ν1 _ k1 k2, ν1 _ k2 (by rw [hz3]; exact Kz), hz3]
    ·
      have hv : G.n.symm (G.n.symm z) ≠ G.n u := by
        intro h
        have : z = u := by rw [← hz3, h, nsv]
        rw [this, nsu, nsv] at h; exact h1 h.symm
      have he : G.n.symm (G.n.symm z) = ev := by
        by_contra h; exact k2 ⟨hv, h⟩
      have hza : z = a1 := by rw [← hz3, he]
      have h3 : G.n.symm a2 = ev := by
        show G.n.symm (G.n.symm (G.n.symm ev)) = ev
        rw [show G.n.symm ev = z from hza.symm]; exact he
      obtain ⟨_, e2, e1⟩ := cyc_ev h3
      rw [hza, e1, e2, νu]
  ·
    have hv : G.n.symm z ≠ G.n u := by
      intro h
      have hzu : z = u := by rw [(Equiv.symm_apply_eq _).1 h, h2]
      rw [hzu, nsu, nsv, nsu] at hz3; exact h1 hz3
    have he : G.n.symm z = ev := by
      by_contra h; exact k1 ⟨hv, h⟩
    have h3 : G.n.symm a2 = ev := by
      show G.n.symm (G.n.symm (G.n.symm ev)) = ev
      rw [← he, hz3]
    have hza : z = a2 := by
      show z = G.n.symm (G.n.symm ev)
      rw [← he]; rw [hz3]
    obtain ⟨_, e2, e1⟩ := cyc_ev h3
    rw [hza, e2, νu, e1]
include hp hb h2 h1 hloop in
theorem smooth_bad_lt : (G.shrink (SmK G u)).bad < G.bad := by
  classical
  obtain ⟨nsu, nsv, feu, fev, Ku, Keu, Kv, Kev, fv, Ka1⟩ := smooth_facts hp hb h2 h1 hloop
  have hbv : G.Bad (G.n u) := by
    intro h; rw [h2, h2] at h; exact h1 h.symm
  let g : {w // (G.shrink (SmK G u)).Bad w} → {z // G.Bad z} := fun w =>
    ⟨w.1.1, fun h => smooth_good hp hb h2 h1 hloop w.1 (not_not.2 h) w.2⟩
  have hg : Injective g := by
    intro x y h
    have h' : (g x).1 = (g y).1 := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext h')
  exact natCard_lt g hg ⟨G.n u, hbv⟩ (by
    rintro ⟨⟨z, hz⟩, _⟩ h; exact hz.1 (congrArg Subtype.val h))
end Smooth
section SplitN
variable {M : Map D} {a b : D}
theorem split_n_inl (hab : a ≠ b) (x : D) : (splitNode M a b).n (.inl x) =
    if x = a then pD else if x = b then qD else .inl (M.n x) := by
  have : (splitNode M a b).n (.inl x) = (split2 M a b).n (.inl x) := by
    simp only [splitNode, stepNF_n, Perm.mul_apply]
    rw [swap_apply_of_ne_of_ne (by simp) (by simp)]
  rw [this, split2_n hab]
theorem split_n_p (hab : a ≠ b) : (splitNode M a b).n pD = .inl (M.n b) := by
  simp [splitNode, split2, split1, stepNF_n, Perm.mul_apply, edgeBase, swap_apply_of_ne_of_ne,
    Ne.symm hab]
theorem split_n_q (_hab : a ≠ b) : (splitNode M a b).n qD = .inl (M.n a) := by
  simp [splitNode, split2, split1, stepNF_n, Perm.mul_apply, edgeBase, swap_apply_of_ne_of_ne]
omit [DecidableEq D] in
theorem bad_of_node {M : Map D} {a z : D} (ha : M.Bad a) (h : M.n.SameCycle a z) : M.Bad z := by
  obtain ⟨m, rfl⟩ := h.exists_nat_pow_eq
  intro hz
  apply ha
  have : (M.n ^ m) (M.n (M.n (M.n a))) = (M.n ^ m) a := by
    have c : ∀ x, (M.n ^ m) (M.n x) = M.n ((M.n ^ m) x) := fun x => by
      rw [← Perm.mul_apply, ← Perm.mul_apply, ← pow_succ, ← pow_succ']
    rw [c, c, c, hz]
  exact (M.n ^ m).injective this
theorem split_bad_lt {a : D} (hn1 : M.n a ≠ a) (h2 : M.n (M.n a) ≠ a) (ha : M.Bad a) :
    (splitNode M a (M.n (M.n a))).bad < M.bad := by
  classical
  set b := M.n (M.n a) with hbdef
  have hab : a ≠ b := Ne.symm h2
  have hna_a : M.n a ≠ a := hn1
  have hna_b : M.n a ≠ b := fun h => hn1 (M.n.injective h.symm)
  set N := splitNode M a b
  have nA : N.n (.inl a) = pD := by rw [split_n_inl hab, if_pos rfl]
  have nP : N.n pD = .inl (M.n b) := split_n_p hab
  have nNA : N.n (.inl (M.n a)) = .inl b := by
    rw [split_n_inl hab, if_neg hna_a, if_neg hna_b]
  have nB : N.n (.inl b) = qD := by rw [split_n_inl hab, if_neg (Ne.symm hab), if_pos rfl]
  have nQ : N.n qD = .inl (M.n a) := split_n_q hab
  have away : ∀ z, ¬ M.n.SameCycle a z → N.n (.inl z) = .inl (M.n z) := by
    intro z hz
    have h1 : z ≠ a := fun h => hz (h ▸ Perm.SameCycle.refl _ _)
    have h2' : z ≠ b := fun h => hz (by rw [h, hbdef]; exact ⟨2, by simp [pow_two]⟩)
    rw [split_n_inl hab, if_neg h1, if_neg h2']
  have scn : ∀ z, ¬ M.n.SameCycle a z → ¬ M.n.SameCycle a (M.n z) :=
    fun z hz h => hz (h.trans (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)).symm)
  have away3 : ∀ z, ¬ M.n.SameCycle a z →
      N.n (N.n (N.n (.inl z))) = .inl (M.n (M.n (M.n z))) := by
    intro z hz
    rw [away z hz, away _ (scn z hz), away _ (scn _ (scn z hz))]
  have hBad : ∀ w : {w // N.Bad w}, ∃ z, w.1 = .inl z ∧ M.Bad z ∨ w.1 = pD := by
    rintro ⟨w | r, hw⟩
    · by_cases hz : M.n.SameCycle a w
      · exact ⟨w, Or.inl ⟨rfl, bad_of_node ha hz⟩⟩
      · refine ⟨w, Or.inl ⟨rfl, fun h => hw ?_⟩⟩
        show N.n (N.n (N.n (.inl w))) = .inl w
        rw [away3 w hz, h]
    · cases r
      · exact ⟨a, Or.inr rfl⟩
      · exfalso; apply hw; show N.n (N.n (N.n qD)) = qD; rw [nQ, nNA, nB]
  let g : {w // N.Bad w} → {z // M.Bad z} := fun w =>
    match w with
    | ⟨.inl z, hw⟩ => ⟨z, by
        by_cases hz : M.n.SameCycle a z
        · exact bad_of_node ha hz
        · exact fun h => hw (by show N.n (N.n (N.n (.inl z))) = .inl z; rw [away3 z hz, h])⟩
    | ⟨.inr _, _⟩ => ⟨M.n a, bad_of_node ha ⟨1, by simp⟩⟩
  have notNA : ¬ N.Bad (.inl (M.n a)) := fun h => h (by rw [nNA, nB, nQ])
  have notB : ¬ N.Bad (.inl b) := fun h => h (by rw [nB, nQ, nNA])
  have notQ : ¬ N.Bad qD := fun h => h (by rw [nQ, nNA, nB])
  have hg : Injective g := by
    rintro ⟨w1 | r1, h1⟩ ⟨w2 | r2, h2⟩ hgw
    · simp only [g, Subtype.mk.injEq] at hgw; subst hgw; rfl
    · simp only [g, Subtype.mk.injEq] at hgw; subst hgw; exact absurd h1 notNA
    · simp only [g, Subtype.mk.injEq] at hgw; subst hgw; exact absurd h2 notNA
    · cases r1 <;> cases r2
      · rfl
      · exact absurd h2 notQ
      · exact absurd h1 notQ
      · rfl
  exact natCard_lt g hg ⟨b, bad_of_node ha ⟨2, by simp [hbdef, pow_two]⟩⟩ (by
    rintro ⟨w | r, hw⟩ h
    · simp only [g, Subtype.mk.injEq] at h; subst h; exact notB hw
    · simp only [g, Subtype.mk.injEq] at h; exact hna_b h)
end SplitN
theorem loop_colorable (hp : G.Plain) (hP : G.Planar) (hb : G.Bridgeless) (hmin : G.MinBelow)
    {u : D} (h2 : G.n (G.n u) = u) (h1 : G.n u ≠ u) (hl : G.e u = G.n u) : G.FourColorable := by
  classical
  set P : D → Prop := fun z => z = u ∨ z = G.n u
  have ev : G.e (G.n u) = u := by rw [← hl, (hp u).1]
  have fz : ∀ z, G.f z = G.n.symm (G.e z) := fun z => by rw [← f_e', (hp z).1]
  have fu : G.f u = u := by rw [fz, hl]; simp
  have fv : G.f (G.n u) = G.n u := by rw [fz, ev, Equiv.symm_apply_eq, h2]
  have hI : G.Invariant P := by
    have gen : ∀ (σ : Perm D), (σ u = u ∧ σ (G.n u) = G.n u) ∨ (σ u = G.n u ∧ σ (G.n u) = u) →
        ∀ z, P (σ z) ↔ P z := by
      intro σ hσ z
      have hu : P (σ u) := by rcases hσ with ⟨a, _⟩ | ⟨a, _⟩ <;> simp [P, a]
      have hv : P (σ (G.n u)) := by rcases hσ with ⟨_, b⟩ | ⟨_, b⟩ <;> simp [P, b]
      constructor
      · intro h
        by_contra hz
        have hz1 : z ≠ u := fun e => hz (Or.inl e)
        have hz2 : z ≠ G.n u := fun e => hz (Or.inr e)
        rcases hσ with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h with h | h
        · exact hz1 (σ.injective (h.trans a.symm))
        · exact hz2 (σ.injective (h.trans b.symm))
        · exact hz2 (σ.injective (h.trans b.symm))
        · exact hz1 (σ.injective (h.trans a.symm))
      · rintro (rfl | rfl)
        · exact hu
        · exact hv
    exact ⟨gen G.e (Or.inr ⟨hl, ev⟩), gen G.n (Or.inr ⟨rfl, h2⟩), gen G.f (Or.inl ⟨fu, fv⟩)⟩
  apply color_of_split hI
  · refine ⟨fun w => if w.1 = u then 0 else 1, fun w => ⟨?_, ?_⟩⟩
    · have : (G.restrict hI).f w = w := by
        apply Subtype.ext; show G.f w.1 = w.1
        rcases w.2 with h | h <;> rw [h]
        · exact fu
        · exact fv
      rw [this]
    · show (if G.e w.1 = u then (0 : Fin 4) else 1) ≠ if w.1 = u then 0 else 1
      rcases w.2 with h | h <;> rw [h]
      · rw [hl, if_neg h1, if_pos rfl]; decide
      · rw [ev, if_pos rfl, if_neg h1]; decide
  · obtain ⟨hP1, hP2⟩ := restrict_planar hI hP
    have hf := (G.orbits_split hI).2.2
    have h2f := two_faces (restrict_bridgeless hI hb) ⟨u, Or.inl rfl⟩
    exact hmin _ _ hP2 (plain_restrict hp hI.compl) (restrict_bridgeless hI.compl hb) (by omega)
theorem colorable_of_noGood
    (hno : ∀ (D : Type u) [DecidableEq D] [Finite D] (G : Map D), G.Planar → G.Plain →
      G.Bridgeless → G.Cubic → G.NoPinch → G.MinBelow → ¬ G.FourColorable → False) :
    ∀ (F : ℕ) (D : Type u) [DecidableEq D] [Finite D] (G : Map D), orbits G.f < F →
      G.Planar → G.Plain → G.Bridgeless → G.FourColorable := by
  intro F
  induction F with
  | zero => intro D _ _ G h; omega
  | succ F ihF =>
    intro D _ _ G hF hP hp hb
    have hminF : ∀ (D' : Type u) [DecidableEq D'] [Finite D'] (M : Map D'), orbits M.f ≤ F →
        M.MinBelow := fun D' _ _ M hM D'' _ _ M' hP' hp' hb' hlt => ihF D'' M' (by omega) hP' hp' hb'
    suffices H : ∀ (B : ℕ) (D' : Type u) [DecidableEq D'] [Finite D'] (M : Map D'), M.bad < B →
        orbits M.f ≤ F → M.Planar → M.Plain → M.Bridgeless → M.FourColorable from
      H _ D G (Nat.lt_succ_self _) (by omega) hP hp hb
    intro B
    induction B with
    | zero => intro D' _ _ M h; omega
    | succ B ihB =>
      intro D' _ _ M hB hMF hMP hMp hMb
      classical
      by_contra hnc
      have hmin := hminF D' M hMF
      have deg1 : ∀ z, M.n z ≠ z := by
        intro z h
        apply hMb z
        have : M.f (M.e z) = z := by rw [f_e', Equiv.symm_apply_eq, h]
        exact (this ▸ sc_f (M.e z)).symm
      by_cases hall : ∀ z, ¬ M.Bad z
      · have hc : M.Cubic := fun z => not_not.1 (hall z)
        have hn : M.NoPinch := fun z h =>
          hnc (pinch hMp hMP hMb hmin (Ne.symm (deg1 z)) ⟨1, by simp⟩ h)
        exact hno D' M hMP hMp hMb hc hn hmin hnc
      push Not at hall
      obtain ⟨z, hz⟩ := hall
      by_cases h2 : M.n (M.n z) = z
      · by_cases hl : M.e z = M.n z
        · exact hnc (loop_colorable hMp hMP hMb hmin h2 (deg1 z) hl)
        · have hK := smK_eclosed (G := M) (u := z) hMp
          have hlt := smooth_bad_lt hMp hMb h2 (deg1 z) hl
          have := ihB _ (M.shrink (SmK M z)) (by omega)
            ((M.faces_shrink_le _).trans hMF) (M.planar_shrink hMp hK hMP)
            (M.plain_shrink hMp hK) (M.bridgeless_shrink hMp hK hMb)
          obtain ⟨κ, hκ⟩ := this
          exact hnc (smooth_lift hMp hMb h2 (deg1 z) hl hκ)
      · by_cases hf : M.f.SameCycle z (M.n (M.n z))
        · exact hnc (pinch hMp hMP hMb hmin (Ne.symm h2) ⟨2, by simp [pow_two]⟩ hf)
        · have hlt := split_bad_lt (M := M) (deg1 z) h2 hz
          have hab : z ≠ M.n (M.n z) := Ne.symm h2
          have hn2 : M.n.SameCycle z (M.n (M.n z)) := ⟨2, by simp [pow_two]⟩
          have := ihB _ (splitNode M z (M.n (M.n z))) (by omega)
            (by rw [split_faces hab]; exact hMF) (split_planar hab hn2 hf hMP)
            (split_plain hMp) (split_bridgeless hab hMb hf)
          obtain ⟨κ, hκ⟩ := this
          exact hnc ⟨_, (split_coloring hab hκ).1⟩
end Map
end FCT
end

-- FCT.Expand
section
namespace FCT
open Equiv Function Relation
universe u
namespace Map
variable {D : Type u} [Finite D] (G : Map D)
def expand : Map (D ⊕ D) :=
  ⟨Equiv.sumComm D D, Equiv.sumCongr G.n G.e,
    (Equiv.sumCongr G.n G.e).symm * (Equiv.sumComm D D).symm, fun x => by simp⟩
variable {G}
theorem expand_e_inl (z : D) : G.expand.e (.inl z) = .inr z := rfl
theorem expand_e_inr (z : D) : G.expand.e (.inr z) = .inl z := rfl
theorem expand_n_inl (z : D) : G.expand.n (.inl z) = .inl (G.n z) := rfl
theorem expand_n_inr (z : D) : G.expand.n (.inr z) = .inr (G.e z) := rfl
theorem expand_f_inl (z : D) : G.expand.f (.inl z) = .inr (G.e.symm z) := rfl
theorem expand_f_inr (z : D) : G.expand.f (.inr z) = .inl (G.n.symm z) := rfl
omit [Finite D] in
theorem f_eq_ne (z : D) : G.f z = G.n.symm (G.e.symm z) := by
  rw [← f_e']; simp
theorem expand_plain : G.expand.Plain := by
  rintro (z | z) <;> exact ⟨rfl, by simp [expand_e_inl, expand_e_inr]⟩
def proj : D ⊕ D → D
  | .inl z => z
  | .inr w => G.f (G.e w)
theorem proj_step (x : D ⊕ D) : G.f.SameCycle (proj (G := G) x) (proj (G := G) (G.expand.f x)) := by
  rcases x with z | w
  · show G.f.SameCycle z (G.f (G.e (G.e.symm z))); simp only [Equiv.apply_symm_apply]; exact sc_f z
  · show G.f.SameCycle (G.f (G.e w)) (G.n.symm w); rw [f_e']
theorem proj_sameCycle {x y : D ⊕ D} (h : G.expand.f.SameCycle x y) :
    G.f.SameCycle (proj (G := G) x) (proj (G := G) y) :=
  sameCycle_rec G.expand.f (R := fun x y => G.f.SameCycle (proj (G := G) x) (proj (G := G) y))
    ⟨fun _ => Perm.SameCycle.refl _ _, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
    (fun x => proj_step x) h
theorem expand_bridgeless (hb : G.Bridgeless) : G.expand.Bridgeless := by
  have key : ∀ z, ¬ G.expand.f.SameCycle (.inl z) (.inr z) := by
    intro z h
    have := proj_sameCycle h
    simp only [proj] at this
    exact hb z (this.trans (sc_f (G.e z)).symm)
  rintro (z | z) h
  · exact key z h
  · exact key z h.symm
omit [Finite D] in
theorem expand_conn {z w : D} (h : G.Conn z w) :
    G.expand.Conn (.inl z) (.inl w) := by
  have hS : Equivalence G.expand.Conn := EqvGen.is_equivalence _
  have le : ∀ x, G.expand.Conn (.inl x) (.inr x) := fun x => EqvGen.rel _ _ (Or.inl rfl)
  have ln : ∀ x, G.expand.Conn (.inl x) (.inl (G.n x)) := fun x => EqvGen.rel _ _ (Or.inr (Or.inl rfl))
  have lr : ∀ x, G.expand.Conn (.inr x) (.inr (G.e x)) := fun x => EqvGen.rel _ _ (Or.inr (Or.inl rfl))
  have le' : ∀ x, G.expand.Conn (.inl x) (.inl (G.e x)) := fun x =>
    hS.trans (le x) (hS.trans (lr x) (hS.symm (le _)))
  have lf : ∀ x, G.expand.Conn (.inl x) (.inl (G.f x)) := by
    intro x
    have h1 : G.expand.Conn (.inl (G.f x)) (.inl x) := by
      have a := ln (G.f x)
      have b : G.n (G.f x) = G.e.symm x := by rw [f_eq_ne]; simp
      rw [b] at a
      have c := le' (G.e.symm x); simp only [Equiv.apply_symm_apply] at c
      exact hS.trans a c
    exact hS.symm h1
  refine eqvGen_le (S := fun a b => G.expand.Conn (.inl a) (.inl b)) ⟨fun _ => hS.refl _,
    fun h => hS.symm h, fun h1 h2 => hS.trans h1 h2⟩ ?_ h
  rintro a b (rfl | rfl | rfl)
  · exact le' a
  · exact ln a
  · exact lf a
theorem expand_components : G.expand.components ≤ G.components := by
  unfold components
  apply Nat.card_le_card_of_surjective
    (Quotient.map (sa := ⟨EqvGen G.Link, EqvGen.is_equivalence _⟩)
      (sb := ⟨EqvGen G.expand.Link, EqvGen.is_equivalence _⟩) Sum.inl
      (fun a b hab => expand_conn hab))
  intro q
  induction q using Quotient.inductionOn with
  | h x =>
    rcases x with z | z
    · exact ⟨Quotient.mk _ z, rfl⟩
    · refine ⟨Quotient.mk _ z, Quotient.sound ?_⟩
      exact EqvGen.rel _ _ (Or.inl rfl)
theorem ncyc_sumCongr [DecidableEq D] (σ τ : Perm D) :
    ncyc (Equiv.sumCongr σ τ) = ncyc σ + ncyc τ := by
  classical
  have hinv : ∀ x, (Equiv.sumCongr σ τ x).isLeft = true ↔ x.isLeft = true := by
    rintro (x | x) <;> simp
  rw [ncyc_split _ (fun u : D ⊕ D => u.isLeft = true) hinv]
  congr 1
  · symm
    let φ : D ≃ {u : D ⊕ D // u.isLeft = true} :=
      ⟨fun x => ⟨.inl x, rfl⟩, fun u => u.1.getLeft u.2, fun x => rfl,
        fun u => Subtype.ext (Sum.inl_getLeft _ _)⟩
    exact ncyc_congr φ σ _ (fun x => rfl)
  · symm
    let φ : D ≃ {u : D ⊕ D // ¬ u.isLeft = true} :=
      ⟨fun b => ⟨.inr b, by simp⟩, fun u => u.1.getRight (by simpa using u.2), fun b => rfl,
        fun u => Subtype.ext (Sum.inr_getRight _ _)⟩
    exact ncyc_congr φ τ _ (fun x => rfl)
theorem expand_planar [DecidableEq D] (hP : G.Planar) : G.expand.Planar := by
  classical
  have hN : orbits G.expand.n = orbits G.n + orbits G.e := by
    rw [orbits_eq, orbits_eq, orbits_eq]; exact ncyc_sumCongr G.n G.e
  have hC := expand_components (G := G)
  have hF : orbits G.f ≤ orbits G.expand.f := by
    unfold orbits
    apply Nat.card_le_card_of_surjective
      (Quotient.map (sa := Perm.SameCycle.setoid G.expand.f) (sb := Perm.SameCycle.setoid G.f)
        (proj (G := G)) (fun a b hab => proj_sameCycle hab))
    intro q
    induction q using Quotient.inductionOn with
    | h z => exact ⟨Quotient.mk _ (.inl z), rfl⟩
  have hE : Nat.card D ≤ orbits G.expand.e := by
    unfold orbits
    apply Nat.card_le_card_of_injective (fun z => (Quotient.mk _ (.inl z) :
      Quotient (Perm.SameCycle.setoid G.expand.e)))
    intro z w h
    have h' : G.expand.e.SameCycle (.inl z) (.inl w) := Quotient.exact h
    have := sameCycle_rec G.expand.e (R := fun x y : D ⊕ D => Sum.elim id id x = Sum.elim id id y)
      ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
      (by rintro (x | x) <;> rfl) h'
    simpa using this
  have hD : Nat.card (D ⊕ D) = Nat.card D + Nat.card D := Nat.card_sum
  have hEu := G.expand.euler_le
  unfold Planar at hP ⊢
  omega
end Map
theorem colorable_of_expand {D : Type u} [Finite D] {G : Map D}
    (h : G.expand.FourColorable) : G.FourColorable := by
  obtain ⟨κ, hκ⟩ := h
  have fpart : ∀ z, κ (.inl (G.f z)) = κ (.inl z) := by
    intro z
    have h1 := (hκ (.inl z)).1
    have h2 := (hκ (G.expand.f (.inl z))).1
    have : (.inl (G.f z) : D ⊕ D) = G.expand.f (G.expand.f (.inl z)) := by
      rw [Map.expand_f_inl, Map.expand_f_inr, Map.f_eq_ne]
    rw [this, h2, h1]
  refine ⟨fun z => κ (.inl z), fun z => ⟨fpart z, ?_⟩⟩
  show κ (.inl (G.e z)) ≠ κ (.inl z)
  have h1 : κ (.inl (G.e z)) = κ (.inr z) := by
    rw [← fpart (G.e z), Map.f_e', ← (hκ (.inr z)).1, Map.expand_f_inr]
  rw [h1]
  exact (hκ (.inl z)).2
theorem fourColor_of_noGood
    (hno : ∀ (D : Type) [DecidableEq D] [Finite D] (G : Map D), G.Planar → G.Plain →
      G.Bridgeless → G.Cubic → G.NoPinch → G.MinBelow → ¬ G.FourColorable → False) :
    FourColorStatement := by
  intro D _ G hP hb
  classical
  apply colorable_of_expand
  exact Map.colorable_of_noGood hno _ _ G.expand (Nat.lt_succ_self _) (Map.expand_planar hP)
    Map.expand_plain (Map.expand_bridgeless hb)
end FCT
end

-- FCT.Rings
section
namespace FCT.Map
open Equiv Function Relation
universe u
variable {D : Type u} [DecidableEq D] [Finite D] {G : Map D} {x : ℕ → D}
theorem succ_mod_ne {k i : ℕ} (hk2 : 2 ≤ k) (hi : i < k) : (i + 1) % k ≠ i := by
  rcases Nat.lt_or_ge (i + 1) k with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · have : i + 1 = k := by omega
    rw [this, Nat.mod_self]; omega
theorem pred_mod_ex {k i : ℕ} (hk : 0 < k) (hi : i < k) : ∃ i' < k, (i' + 1) % k = i := by
  rcases Nat.eq_zero_or_pos i with h | h
  · exact ⟨k - 1, by omega, by rw [h, Nat.sub_add_cancel hk, Nat.mod_self]⟩
  · exact ⟨i - 1, by omega, by rw [Nat.sub_add_cancel h, Nat.mod_eq_of_lt hi]⟩
omit [DecidableEq D] [Finite D] in
theorem nn_eq (hc : G.Cubic) (y : D) : G.n (G.n y) = G.n.symm y := by
  rw [← ninv2 hc]; simp
section Third
variable (hp : G.Plain) {k : ℕ} (hk2 : 2 ≤ k)
  (hX : ∀ i j, i < k → j < k → (x i = x j ∨ x i = G.e (x j)) → i = j)
  (hF : ∀ i j, i < k → j < k → G.f.SameCycle (x i) (x j) → i = j)
  (hR : ∀ i, i < k → G.f.SameCycle (G.e (x i)) (x ((i + 1) % k)))
  (hP : G.Planar)
include hp hk2 hX hF hR hP in
theorem third_K (hc : G.Cubic) {i : ℕ} (hi : i < k)
    (hno : ¬ ∃ z, ∀ m, G.Inner (ringSide G x k) ((⇑G.f)^[m] z)) :
    G.n.symm (x i) = x ((i + 1) % k) ∨ ∃ j < k, G.f.SameCycle (x j) (G.n (x i)) := by
  have hk : 0 < k := by omega
  have hfe : G.f (G.e (G.f (G.e (x i)))) = G.n (x i) := by rw [f_e', f_e', ninv2 hc]
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  apply hno
  apply whole_K hp hk2 hX hF hR hP hi
  · intro hw
    rw [f_e'] at hw
    have hs : G.f.SameCycle (x ((i + 1) % k)) (G.n.symm (x i)) := by
      rw [← f_e']; exact (hR i hi).symm.trans (sc_f _)
    rcases bad_face' hF hR hi hw hs with h | h
    · exact h1 h
    · have hfix : IsFixedPt G.f (G.e (x i)) := by
        show G.f (G.e (x i)) = G.e (x i); rw [f_e']; exact h
      have h3 := (hR i hi).eq_of_left hfix
      exact succ_mod_ne hk2 hi (hX _ _ (Nat.mod_lt _ hk) hi (Or.inr h3.symm))
  · intro j hj h
    exact h2 j hj (h.trans (by rw [← hfe]; exact sc_f _))
include hp hk2 hX hF hR hP in
theorem third_Kc (hc : G.Cubic) {i : ℕ} (hi : i < k)
    (hno : ¬ ∃ z, ∀ m, G.Inner (Kc (ringSide G x k)) ((⇑G.f)^[m] z)) :
    (∃ i' < k, (i' + 1) % k = i ∧ G.f (x i) = G.e (x i')) ∨
      ∃ j < k, G.f.SameCycle (x j) (G.n (G.e (x i))) := by
  have hk : 0 < k := by omega
  have hw' : G.f (x i) = G.n.symm (G.e (x i)) := by rw [← f_e', (hp _).1]
  have hfe : G.f (G.e (G.f (x i))) = G.n (G.e (x i)) := by rw [f_e', hw', ninv2 hc]
  obtain ⟨i', hi', hii⟩ := pred_mod_ex hk hi
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  apply hno
  apply whole_Kc hp hk2 hX hF hR hP hi
  · intro hw
    have hs : G.f.SameCycle (x ((i' + 1) % k)) (G.f (x i)) := by rw [hii]; exact sc_f _
    rcases bad_face' hF hR hi' hw hs with h | h
    · rw [hii] at h
      have hfix : IsFixedPt G.f (x i) := h
      have h3 : G.f.SameCycle (G.e (x i')) (x i) := by rw [← hii]; exact hR i' hi'
      have h4 := h3.symm.eq_of_left hfix
      have := hX _ _ hi hi' (Or.inr h4)
      subst this
      exact succ_mod_ne hk2 hi hii
    · exact h1 i' hi' hii h
  · intro j hj h
    exact h2 j hj (h.trans (by rw [← hfe]; exact sc_f _))
end Third
theorem tri_node (hp : G.Plain) (hP : G.Planar) (hb : G.Bridgeless) (hmin : G.MinBelow)
    (hc : G.Cubic) (hn : G.NoPinch) (hnc : ¬ G.FourColorable)
    (hX : ∀ i j, i < 3 → j < 3 → (x i = x j ∨ x i = G.e (x j)) → i = j)
    (hF : ∀ i j, i < 3 → j < 3 → G.f.SameCycle (x i) (x j) → i = j)
    (hR : ∀ i, i < 3 → G.f.SameCycle (G.e (x i)) (x ((i + 1) % 3))) :
    ∃ y, ∀ j < 3, G.f.SameCycle (x j) y ∨ G.f.SameCycle (x j) (G.n y) ∨
      G.f.SameCycle (x j) (G.n.symm y) := by
  have hk2 : 2 ≤ 3 := by omega
  have cover : ∀ y a b c, a < 3 → b < 3 → c < 3 → G.f.SameCycle (x a) y →
      G.f.SameCycle (x b) (G.n.symm y) → G.f.SameCycle (x c) (G.n y) →
      ∀ j < 3, G.f.SameCycle (x j) y ∨ G.f.SameCycle (x j) (G.n y) ∨
        G.f.SameCycle (x j) (G.n.symm y) := by
    intro y a b c ha hb' hc' h1 h2 h3 j hj
    have hab : a ≠ b := fun h => by subst h; exact nopinch' hn y (h1.symm.trans h2)
    have hac : a ≠ c := fun h => by subst h; exact hn y (h1.symm.trans h3)
    have hbc : b ≠ c := fun h => by
      subst h; exact hn (G.n y) (by rw [nn_eq hc]; exact h3.symm.trans h2)
    have : j = a ∨ j = b ∨ j = c := by omega
    rcases this with h | h | h <;> subst h
    · exact Or.inl h1
    · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl h3)
  by_cases hin : ∃ z, ∀ m, G.Inner (ringSide G x 3) ((⇑G.f)^[m] z)
  · by_cases hout : ∃ z, ∀ m, G.Inner (Kc (ringSide G x 3)) ((⇑G.f)^[m] z)
    · exact absurd (ring_birkhoff hp hk2 hX hF hR hP hb hmin (by omega) hin hout) hnc
    · have hw' : ∀ i, G.f (x i) = G.n.symm (G.e (x i)) := fun i => by rw [← f_e', (hp _).1]
      have side : ∀ i < 3, (∃ j < 3, G.f.SameCycle (x j) (G.n (G.e (x i)))) →
          ∃ y, ∀ j < 3, G.f.SameCycle (x j) y ∨ G.f.SameCycle (x j) (G.n y) ∨
            G.f.SameCycle (x j) (G.n.symm y) := by
        rintro i hi ⟨j, hj, h⟩
        refine ⟨G.e (x i), cover _ ((i + 1) % 3) i j (Nat.mod_lt _ (by omega)) hi hj
          (hR i hi).symm ?_ h⟩
        rw [← hw']; exact sc_f _
      rcases third_Kc hp hk2 hX hF hR hP hc (i := 0) (by omega) hout with
        ⟨i', hi', hii, h0⟩ | h
      · have hi2 : i' = 2 := by
          interval_cases i' <;> first | rfl | (norm_num at hii)
        subst hi2
        rcases third_Kc hp hk2 hX hF hR hP hc (i := 2) (by omega) hout with
          ⟨i'', hi'', hii2, h2⟩ | h
        · have hi1 : i'' = 1 := by
            interval_cases i'' <;> first | rfl | (norm_num at hii2)
          subst hi1
          refine ⟨G.e (x 0), cover _ 1 0 2 (by omega) (by omega) (by omega) (hR 0 (by omega)).symm
            ?_ ?_⟩
          · rw [← hw']; exact sc_f _
          · rw [← ninv2 hc, ← hw', h0, ← hw']; exact sc_f _
        · exact side 2 (by omega) h
      · exact side 0 (by omega) h
  · have side : ∀ i < 3, (∃ j < 3, G.f.SameCycle (x j) (G.n (x i))) →
        ∃ y, ∀ j < 3, G.f.SameCycle (x j) y ∨ G.f.SameCycle (x j) (G.n y) ∨
          G.f.SameCycle (x j) (G.n.symm y) := by
      rintro i hi ⟨j, hj, h⟩
      refine ⟨x i, cover _ i ((i + 1) % 3) j hi (Nat.mod_lt _ (by omega)) hj
        (Perm.SameCycle.refl _ _) ?_ h⟩
      rw [← f_e']; exact (hR i hi).symm.trans (sc_f _)
    rcases third_K hp hk2 hX hF hR hP hc (i := 0) (by omega) hin with h0 | h
    · rcases third_K hp hk2 hX hF hR hP hc (i := 1) (by omega) hin with h1 | h
      · refine ⟨x 0, cover _ 0 1 2 (by omega) (by omega) (by omega) (Perm.SameCycle.refl _ _)
          ?_ ?_⟩
        · rw [h0]
        · rw [← ninv2 hc, h0, h1]
      · exact side 1 (by omega) h
    · exact side 0 (by omega) h
def RAdj (G : Map D) (x : ℕ → D) (p q : ℕ) : Prop :=
  ∃ d, G.f.SameCycle (x p) d ∧ G.f.SameCycle (x q) (G.e d)
omit [DecidableEq D] [Finite D] in
theorem RAdj.symm (hp : G.Plain) {p q : ℕ} (h : RAdj G x p q) : RAdj G x q p := by
  obtain ⟨d, h1, h2⟩ := h
  exact ⟨G.e d, h2, by rw [(hp d).1]; exact h1⟩
omit [DecidableEq D] in
theorem node_chord (hp : G.Plain) (hc : G.Cubic) (hn : G.NoPinch) {y : D} {a b c : ℕ}
    (ha : a < 4) (hb : b < 4) (hc' : c < 4) (h1 : G.f.SameCycle (x a) y)
    (h2 : G.f.SameCycle (x b) (G.n.symm y)) (h3 : G.f.SameCycle (x c) (G.n y)) :
    RAdj G x 0 2 ∨ RAdj G x 1 3 := by
  have hab : a ≠ b := fun h => by subst h; exact nopinch' hn y (h1.symm.trans h2)
  have hac : a ≠ c := fun h => by subst h; exact hn y (h1.symm.trans h3)
  have hbc : b ≠ c := fun h => by
    subst h; exact hn (G.n y) (by rw [nn_eq hc]; exact h3.symm.trans h2)
  have e1 : RAdj G x c a := ⟨G.n y, h3, by
    refine h1.trans ?_
    have h := (sc_f (G := G) (G.e (G.n y))).symm
    have hy : G.f (G.e (G.n y)) = y := by rw [f_e']; simp
    rwa [hy] at h⟩
  have e2 : RAdj G x b c := ⟨G.n.symm y, h2, by
    refine h3.trans ?_
    have h := (sc_f (G := G) (G.e (G.n.symm y))).symm
    have hy : G.f (G.e (G.n.symm y)) = G.n y := by rw [f_e', ninv2 hc]
    rwa [hy] at h⟩
  have e3 : RAdj G x a b := ⟨y, h1, by
    refine h2.trans ?_
    have h := (sc_f (G := G) (G.e y)).symm
    rwa [f_e'] at h⟩
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    first
    | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc
    | exact Or.inl e1 | exact Or.inl (e1.symm hp) | exact Or.inr e1 | exact Or.inr (e1.symm hp)
    | exact Or.inl e2 | exact Or.inl (e2.symm hp) | exact Or.inr e2 | exact Or.inr (e2.symm hp)
    | exact Or.inl e3 | exact Or.inl (e3.symm hp) | exact Or.inr e3 | exact Or.inr (e3.symm hp)
theorem quad_chord (hp : G.Plain) (hP : G.Planar) (hb : G.Bridgeless) (hmin : G.MinBelow)
    (hc : G.Cubic) (hn : G.NoPinch) (hnc : ¬ G.FourColorable)
    (hX : ∀ i j, i < 4 → j < 4 → (x i = x j ∨ x i = G.e (x j)) → i = j)
    (hF : ∀ i j, i < 4 → j < 4 → G.f.SameCycle (x i) (x j) → i = j)
    (hR : ∀ i, i < 4 → G.f.SameCycle (G.e (x i)) (x ((i + 1) % 4))) :
    RAdj G x 0 2 ∨ RAdj G x 1 3 := by
  have hk2 : 2 ≤ 4 := by omega
  have n3 : ∀ z, G.n.symm (G.n.symm (G.n.symm z)) = z := fun z => by rw [ninv2 hc]; simp
  by_cases hin : ∃ z, ∀ m, G.Inner (ringSide G x 4) ((⇑G.f)^[m] z)
  · by_cases hout : ∃ z, ∀ m, G.Inner (Kc (ringSide G x 4)) ((⇑G.f)^[m] z)
    · exact absurd (ring_birkhoff hp hk2 hX hF hR hP hb hmin le_rfl hin hout) hnc
    · have hw' : ∀ i, G.f (x i) = G.n.symm (G.e (x i)) := fun i => by rw [← f_e', (hp _).1]
      have side : ∀ i < 4, (∃ j < 4, G.f.SameCycle (x j) (G.n (G.e (x i)))) →
          RAdj G x 0 2 ∨ RAdj G x 1 3 := by
        rintro i hi ⟨j, hj, h⟩
        exact node_chord hp hc hn (Nat.mod_lt _ (by omega)) hi hj (hR i hi).symm
          (by rw [← hw']; exact sc_f _) h
      have pred : ∀ i i', i' < 4 → (i' + 1) % 4 = i → i' = (i + 3) % 4 := by
        intro i i' hi' h; interval_cases i' <;> simp at h <;> subst h <;> rfl
      rcases third_Kc hp hk2 hX hF hR hP hc (i := 0) (by omega) hout with
        ⟨i0, hi0, hii0, h0⟩ | h
      · obtain rfl := pred 0 i0 hi0 hii0
        rcases third_Kc hp hk2 hX hF hR hP hc (i := 3) (by omega) hout with
          ⟨i3, hi3, hii3, h3⟩ | h
        · obtain rfl := pred 3 i3 hi3 hii3
          rcases third_Kc hp hk2 hX hF hR hP hc (i := 2) (by omega) hout with
            ⟨i2, hi2, hii2, h2⟩ | h
          · obtain rfl := pred 2 i2 hi2 hii2
            simp only [show (0 + 3) % 4 = 3 by rfl, show (3 + 3) % 4 = 2 by rfl,
              show (2 + 3) % 4 = 1 by rfl, hw'] at h0 h3 h2
            have : G.e (x 1) = G.e (x 0) := by rw [← h2, ← h3, ← h0, n3]
            exact absurd (hX 1 0 (by omega) (by omega) (Or.inl (G.e.injective this)))
              (by omega)
          · exact side 2 (by omega) h
        · exact side 3 (by omega) h
      · exact side 0 (by omega) h
  · have side : ∀ i < 4, (∃ j < 4, G.f.SameCycle (x j) (G.n (x i))) →
        RAdj G x 0 2 ∨ RAdj G x 1 3 := by
      rintro i hi ⟨j, hj, h⟩
      exact node_chord hp hc hn hi (Nat.mod_lt _ (by omega)) hj (Perm.SameCycle.refl _ _)
        (by rw [← f_e']; exact (hR i hi).symm.trans (sc_f _)) h
    rcases third_K hp hk2 hX hF hR hP hc (i := 0) (by omega) hin with h0 | h
    · rcases third_K hp hk2 hX hF hR hP hc (i := 1) (by omega) hin with h1 | h
      · rcases third_K hp hk2 hX hF hR hP hc (i := 2) (by omega) hin with h2 | h
        · have : x 3 = x 0 := by
            have := n3 (x 0)
            simp only [show (0 + 1) % 4 = 1 by rfl, show (1 + 1) % 4 = 2 by rfl,
              show (2 + 1) % 4 = 3 by rfl] at h0 h1 h2
            rw [h0, h1, h2] at this; exact this
          exact absurd (hX 3 0 (by omega) (by omega) (Or.inl this)) (by omega)
        · exact side 2 (by omega) h
      · exact side 1 (by omega) h
    · exact side 0 (by omega) h
end FCT.Map
end

-- FCT.Configs.Faces
section
namespace FCT.Configs
open FCT.Dred
def faceConf (s : ℕ) : Conf where
  m := 3 * s
  nL := (List.range (3 * s)).map fun j => if j % 3 = 2 then j - 2 else j + 1
  niL := (List.range (3 * s)).map fun j => if j % 3 = 0 then j + 2 else j - 1
  eL := (List.range (3 * s)).map fun j =>
    if j % 3 = 0 then 3 * ((j / 3 + 1) % s) + 1
    else if j % 3 = 1 then 3 * ((j / 3 + s - 1) % s) else j
  faceL := (List.range (3 * s)).map fun j =>
    if j % 3 = 0 then s else if j % 3 = 1 then (j / 3 + s - 1) % s else j / 3
  ringL := (List.range s).map fun i => 3 * i + 2
  nF := s + 1
theorem face2_valid : (faceConf 2).valid = true := by decide +kernel
theorem face3_valid : (faceConf 3).valid = true := by decide +kernel
theorem face4_valid : (faceConf 4).valid = true := by decide +kernel
end FCT.Configs
end

-- FCT.Leaves
section
namespace FCT.Leaves
open FCT.Dred FCT.Configs
def bad (C : Conf) : ℕ := (List.range (4 ^ C.k)).foldl (fun b t =>
  bif properV C.k (dec C.k t) && !C.goodV (dec C.k t) then Nat.lor b (Nat.shiftLeft 1 t) else b) 0
def words (C : Conf) : List ℕ := (List.range (4 ^ C.k)).filter (Nat.testBit (bad C))
theorem dred_of (C : Conf) (h : initChunk C (bad C) 0 (4 ^ C.k) = true) (h' : stepsOK C.k (bad C) (words C) 0 = true) : DRed C :=
  ⟨_, h, fun _ hK hlen h0 => inv_zero (stepsOK_inv hK hlen _ _ _ h' h0)⟩
theorem face2 : DRed (faceConf 2) := dred_of _ (by decide +kernel) (by decide +kernel)
theorem face3 : DRed (faceConf 3) := dred_of _ (by decide +kernel) (by decide +kernel)
theorem face4 : DRed (faceConf 4) := dred_of _ (by decide +kernel) (by decide +kernel)
end FCT.Leaves
end

-- FCT.SmallFaces
section
namespace FCT.Map
open Equiv Function FCT.Dred FCT.Configs
universe u
section FC
variable {s j : ℕ}
theorem fc_nC (hj : j < 3 * s) : (faceConf s).nC j = if j % 3 = 2 then j - 2 else j + 1 :=
  get_map_range (fun j => if j % 3 = 2 then j - 2 else j + 1) hj
theorem fc_eC (hj : j < 3 * s) : (faceConf s).eC j = if j % 3 = 0 then 3 * ((j / 3 + 1) % s) + 1
    else if j % 3 = 1 then 3 * ((j / 3 + s - 1) % s) else j :=
  get_map_range (fun j => if j % 3 = 0 then 3 * ((j / 3 + 1) % s) + 1
    else if j % 3 = 1 then 3 * ((j / 3 + s - 1) % s) else j) hj
theorem fc_inner (hj : j < 3 * s) : (faceConf s).inner j = true ↔ j % 3 ≠ 2 := by
  simp only [Conf.inner, fc_eC hj, bne_iff_ne, ne_eq]
  generalize (j / 3 + 1) % s = A
  generalize (j / 3 + s - 1) % s = B
  split_ifs <;> omega
end FC
variable {D : Type u} [DecidableEq D] [Finite D] {G : Map D}
def nd (G : Map D) (a : ℕ) (u : D) : D := if a = 0 then u else if a = 1 then G.n u else G.n (G.n u)
theorem nd0 (u : D) : G.nd 0 u = u := rfl
theorem nd1 (u : D) : G.nd 1 u = G.n u := rfl
theorem nd2 (u : D) : G.nd 2 u = G.n (G.n u) := rfl
theorem nd_eq (hc : G.Cubic) (hn : G.NoPinch) {a b : ℕ} {u v : D} (ha : a < 3) (hb : b < 3)
    (h : G.nd a u = G.nd b v) (hs : G.f.SameCycle u v) : a = b ∧ u = v := by
  have nn := nn_eq hc
  interval_cases a <;> interval_cases b <;> simp only [nd0, nd1, nd2] at h
  · exact ⟨rfl, h⟩
  · rw [h] at hs; exact absurd hs.symm (hn v)
  · rw [h, nn] at hs; exact absurd hs.symm (nopinch' hn v)
  · rw [← h] at hs; exact absurd hs (hn u)
  · exact ⟨rfl, G.n.injective h⟩
  · rw [G.n.injective h] at hs; exact absurd hs.symm (hn v)
  · rw [← h, nn] at hs; exact absurd hs (nopinch' hn u)
  · rw [← G.n.injective h] at hs; exact absurd hs (hn u)
  · exact ⟨rfl, G.n.injective (G.n.injective h)⟩
section Occ
variable (hp : G.Plain) (hc : G.Cubic) (hn : G.NoPinch) {s : ℕ} {y0 : D}
  (hper : (⇑G.f)^[s] y0 = y0)
  (hinj : ∀ i l, i < s → l < s → (⇑G.f)^[i] y0 = (⇑G.f)^[l] y0 → i = l)
def fφ (G : Map D) (y0 : D) (j : ℕ) : D := G.nd (j % 3) ((⇑G.f)^[j / 3] y0)
theorem fφ_eq (i a : ℕ) (ha : a < 3) : fφ G y0 (3 * i + a) = G.nd a ((⇑G.f)^[i] y0) := by
  simp only [fφ]; congr 2 <;> omega
theorem split3 (j : ℕ) : ∃ i a, a < 3 ∧ j = 3 * i + a :=
  ⟨j / 3, j % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod j 3).symm⟩
theorem sc_iter (i l : ℕ) : G.f.SameCycle ((⇑G.f)^[i] y0) ((⇑G.f)^[l] y0) :=
  (sameCycle_iter G.f i y0).symm.trans (sameCycle_iter G.f l y0)
include hper in
theorem per_mod (m : ℕ) : (⇑G.f)^[m % s] y0 = (⇑G.f)^[m] y0 :=
  (show IsPeriodicPt G.f s y0 from hper).iterate_mod_apply m
include hc hn hinj in
theorem fφ_inj (j : ℕ) (hj : j < 3 * s) (j' : ℕ) (hj' : j' < 3 * s) (h : fφ G y0 j = fφ G y0 j') :
    j = j' := by
  obtain ⟨i, a, ha, rfl⟩ := split3 j
  obtain ⟨l, b, hb, rfl⟩ := split3 j'
  rw [fφ_eq i a ha, fφ_eq l b hb] at h
  obtain ⟨rfl, h2⟩ := nd_eq hc hn ha hb h (sc_iter i l)
  have := hinj i l (by omega) (by omega) h2
  omega
include hc in
theorem fφ_n (j : ℕ) (hj : j < 3 * s) : G.n (fφ G y0 j) = fφ G y0 ((faceConf s).nC j) := by
  rw [fc_nC hj]
  obtain ⟨i, a, ha, rfl⟩ := split3 j
  interval_cases a
  · rw [if_neg (by omega), fφ_eq i 0 (by omega), show 3 * i + 0 + 1 = 3 * i + 1 by omega,
      fφ_eq i 1 (by omega)]; simp [nd0, nd1]
  · rw [if_neg (by omega), fφ_eq i 1 (by omega), show 3 * i + 1 + 1 = 3 * i + 2 by omega,
      fφ_eq i 2 (by omega)]; simp [nd1, nd2]
  · rw [if_pos (by omega), fφ_eq i 2 (by omega), show 3 * i + 2 - 2 = 3 * i + 0 by omega,
      fφ_eq i 0 (by omega)]; simp [nd0, nd2, hc _]
include hp hper in
theorem fφ_e (j : ℕ) (hj : j < 3 * s) (hin : (faceConf s).inner j = true) :
    G.e (fφ G y0 j) = fφ G y0 ((faceConf s).eC j) := by
  have hs : 0 < s := by omega
  rw [fc_inner hj] at hin
  have fz : ∀ z, G.f z = G.n.symm (G.e z) := fun z => by rw [← f_e', (hp z).1]
  rw [fc_eC hj]
  obtain ⟨i, a, ha, rfl⟩ := split3 j
  interval_cases a
  · rw [if_pos (by omega), show (3 * i + 0) / 3 = i by omega, fφ_eq i 0 (by omega),
      fφ_eq _ 1 (by omega), per_mod hper, iterate_succ_apply']
    simp [nd0, nd1, fz]
  · rw [if_neg (by omega), if_pos (by omega), show (3 * i + 1) / 3 = i by omega, fφ_eq i 1 (by omega),
      show 3 * ((i + s - 1) % s) = 3 * ((i + s - 1) % s) + 0 by rfl, fφ_eq _ 0 (by omega),
      per_mod hper]
    have hW : G.f ((⇑G.f)^[i + s - 1] y0) = (⇑G.f)^[i] y0 := by
      rw [← iterate_succ_apply' G.f, show (i + s - 1).succ = i + s by omega, iterate_add_apply,
        hper]
    simp only [nd0, nd1]
    rw [← hW, fz]; simp [(hp _).1]
  · omega
include hp hc hn in
theorem fφ_cut (i l : ℕ) (b : ℕ) (hb : b < 2) :
    G.e (G.nd 2 ((⇑G.f)^[i] y0)) ≠ G.nd b ((⇑G.f)^[l] y0) := by
  have fz : ∀ z, G.f z = G.n.symm (G.e z) := fun z => by rw [← f_e', (hp z).1]
  set Y := (⇑G.f)^[i] y0
  set Z := (⇑G.f)^[l] y0
  have hYZ : G.f.SameCycle Y Z := sc_iter i l
  intro h
  interval_cases b <;> simp only [nd0, nd1, nd2] at h
  ·
    have : G.f Z = G.n Y := by rw [← h, f_e']; simp
    exact hn Y (hYZ.trans (by rw [← this]; exact sc_f Z))
  ·
    have : G.f (G.n (G.n Y)) = Z := by rw [fz, h]; simp
    have h3 : G.f.SameCycle (G.n (G.n Y)) Z := by rw [← this]; exact sc_f _
    exact nopinch' hn Y (by rw [← nn_eq hc]; exact hYZ.trans h3.symm)
def faceOcc (_hch : ∀ i l, i < s → l < s →
      G.e (G.n (G.n ((⇑G.f)^[i] y0))) ≠ G.n (G.n ((⇑G.f)^[l] y0))) :
    Occ (faceConf s) G where
  φ := fφ G y0
  inj := fun y hy y' hy' h => fφ_inj hc hn hinj y hy y' hy' h
  hn := fun y hy => fφ_n hc y hy
  he := fun y hy hin => fφ_e hp hper y hy hin
end Occ
theorem chord_f (hp : G.Plain) (hP : G.Planar) (hb : G.Bridgeless) (hmin : G.MinBelow)
    (hc : G.Cubic) (hn : G.NoPinch) (hnc : ¬ G.FourColorable) {u v : D}
    (hs : G.f.SameCycle u v) (h : G.e (G.n (G.n u)) = G.n (G.n v)) : G.f u = v := by
  have fz : ∀ z, G.f z = G.n.symm (G.e z) := fun z => by rw [← f_e', (hp z).1]
  have fw : G.f (G.e (G.n v)) = v := by rw [f_e']; simp
  have h1 : G.f.SameCycle u (G.e (G.n v)) := by
    have : G.f.SameCycle (G.e (G.n v)) v := by
      have := sc_f (G := G) (G.e (G.n v)); rwa [fw] at this
    exact hs.trans this.symm
  have a1 : G.f (G.e u) = G.n (G.n u) := by rw [f_e', nn_eq hc]
  have a2 : G.f (G.n (G.n u)) = G.n v := by rw [fz, h]; simp
  have h2 : G.f.SameCycle (G.e u) (G.e (G.e (G.n v))) := by
    rw [(hp _).1]
    have b1 := sc_f (G := G) (G.e u); rw [a1] at b1
    have b2 := sc_f (G := G) (G.n (G.n u)); rw [a2] at b2
    exact b1.trans b2
  have := one_edge hp hP hb hmin hc hn hnc h1 h2
  rw [this, fw]
theorem reps_col {P : D → Prop} (h : G.Invariant P) (hb : G.Bridgeless) (r : Fin 4 → D)
    (hcov : ∀ z, P z → ∃ c, G.f.SameCycle (r c) z) : (G.restrict h).FourColorable := by
  classical
  let κ : D → Fin 4 := fun z => if G.f.SameCycle (r 0) z then 0 else if G.f.SameCycle (r 1) z then 1
    else if G.f.SameCycle (r 2) z then 2 else 3
  have spec : ∀ z, P z → G.f.SameCycle (r (κ z)) z := by
    intro z hz
    obtain ⟨c, hcz⟩ := hcov z hz
    simp only [κ]
    split_ifs with h0 h1 h2
    · exact h0
    · exact h1
    · exact h2
    · have key : ∀ c : Fin 4, c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by decide
      rcases key c with rfl | rfl | rfl | rfl
      · exact absurd hcz h0
      · exact absurd hcz h1
      · exact absurd hcz h2
      · exact hcz
  refine ⟨fun w => κ w.1, fun w => ⟨?_, ?_⟩⟩
  · show κ (G.f w.1) = κ w.1
    simp only [κ, Perm.sameCycle_apply_right]
  · show κ (G.e w.1) ≠ κ w.1
    intro he
    have s1 := spec _ ((h.e w.1).2 w.2)
    have s2 := spec _ w.2
    rw [he] at s1
    exact hb w.1 (s2.symm.trans s1)
theorem theta_col (hp : G.Plain) (hP : G.Planar) (hb : G.Bridgeless) (hmin : G.MinBelow)
    (hc : G.Cubic) (_hn : G.NoPinch) {y0 : D} (hper : (⇑G.f)^[2] y0 = y0)
    {i l : ℕ} (hi : i < 2) (hl : l < 2)
    (h : G.e (G.n (G.n ((⇑G.f)^[i] y0))) = G.n (G.n ((⇑G.f)^[l] y0))) : G.FourColorable := by
  classical
  have S := Conf.spec_of_valid _ face2_valid
  have hil : i ≠ l := fun e => by subst e; exact (hp _).2 h
  have hcut : ∀ i' < 2, G.e (fφ G y0 (3 * i' + 2)) = fφ G y0 (3 * i + 2) ∨
      G.e (fφ G y0 (3 * i' + 2)) = fφ G y0 (3 * l + 2) := by
    intro i' hi'
    rw [fφ_eq _ 2 (by omega), fφ_eq _ 2 (by omega), fφ_eq _ 2 (by omega), nd2, nd2, nd2]
    rcases (show i' = i ∨ i' = l by omega) with rfl | rfl
    · exact Or.inr h
    · left; rw [← h, (hp _).1]
  set P : D → Prop := fun z => ∃ j < 6, fφ G y0 j = z with hPdef
  have ce : ∀ z, P z → P (G.e z) := by
    rintro z ⟨j, hj, rfl⟩
    by_cases hin : (faceConf 2).inner j = true
    · exact ⟨_, S.eC_lt j hj, (fφ_e hp hper j hj hin).symm⟩
    · have h2 : j % 3 = 2 := by
        by_contra h'; exact hin ((fc_inner (s := 2) hj).2 h')
      obtain ⟨i', a, ha, rfl⟩ := split3 j
      have : a = 2 := by omega
      subst this
      rcases hcut i' (by omega) with e | e
      · exact ⟨_, by omega, e.symm⟩
      · exact ⟨_, by omega, e.symm⟩
  have cn : ∀ z, P z → P (G.n z) := by
    rintro z ⟨j, hj, rfl⟩
    exact ⟨_, S.nC_lt j hj, (fφ_n hc j hj).symm⟩
  have fz : ∀ z, G.f z = G.n (G.n (G.e z)) := fun z => by rw [nn_eq hc, ← f_e', (hp z).1]
  have hI : G.Invariant P := by
    refine ⟨fun z => ⟨fun hz => ?_, ce z⟩, fun z => ⟨fun hz => ?_, cn z⟩,
      fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
    · have := ce _ hz; rwa [(hp z).1] at this
    · have := cn _ (cn _ hz); rwa [hc z] at this
    · have e1 : G.e z = G.n (G.f z) := by rw [fz, hc]
      have := ce _ (e1 ▸ cn _ hz); rwa [(hp z).1] at this
    · rw [fz]; exact cn _ (cn _ (ce _ hz))
  apply color_of_split hI
  · have hY : ∀ i, G.f (G.e ((⇑G.f)^[i] y0)) = G.n (G.n ((⇑G.f)^[i] y0)) := fun i => by
      rw [f_e', nn_eq hc]
    have e0 := fφ_e hp hper (s := 2) 0 (by omega) (by decide)
    have e3 := fφ_e hp hper (s := 2) 3 (by omega) (by decide)
    refine reps_col hI hb ![y0, G.e y0, G.e (G.f y0), y0] ?_
    rintro z ⟨j, hj, rfl⟩
    interval_cases j
    · exact ⟨0, Perm.SameCycle.refl _ _⟩
    · refine ⟨2, ?_⟩
      have : G.e (fφ G y0 3) = fφ G y0 1 := by rw [e3]; rfl
      rw [← this]; exact Perm.SameCycle.refl _ _
    · refine ⟨1, ?_⟩
      have := sc_f (G := G) (G.e y0); rw [show G.f (G.e y0) = G.n (G.n y0) from hY 0] at this
      exact this
    · exact ⟨0, sameCycle_iter G.f 1 y0⟩
    · refine ⟨1, ?_⟩
      have : G.e (fφ G y0 0) = fφ G y0 4 := by rw [e0]; rfl
      rw [← this]; exact Perm.SameCycle.refl _ _
    · refine ⟨2, ?_⟩
      have := sc_f (G := G) (G.e (G.f y0)); rw [show G.f (G.e (G.f y0)) = G.n (G.n (G.f y0)) from hY 1] at this
      exact this
  · have hpl := restrict_planar hI hP
    have hor := (G.orbits_split hI).2.2
    have h2f := two_faces (restrict_bridgeless hI hb) ⟨y0, ⟨0, by omega, rfl⟩⟩
    exact hmin _ _ hpl.2 (plain_restrict hp hI.compl) (restrict_bridgeless hI.compl hb) (by omega)
theorem face_ge5 (hp : G.Plain) (hP : G.Planar) (hb : G.Bridgeless) (hmin : G.MinBelow)
    (hc : G.Cubic) (hn : G.NoPinch) (hnc : ¬ G.FourColorable) (y0 : D) :
    5 ≤ minimalPeriod G.f y0 := by
  have h0 := periodic_pos G.f y0
  have hper : (⇑G.f)^[minimalPeriod G.f y0] y0 = y0 := iterate_minimalPeriod
  have hinj : ∀ i l, i < minimalPeriod G.f y0 → l < minimalPeriod G.f y0 →
      (⇑G.f)^[i] y0 = (⇑G.f)^[l] y0 → i = l :=
    fun i l hi hl h => (iterate_eq_iterate_iff_of_lt_minimalPeriod hi hl).1 h
  by_contra hlt
  push Not at hlt
  generalize minimalPeriod G.f y0 = s at h0 hper hinj hlt
  have turn : ∀ i l, i < s → l < s →
      G.e (G.n (G.n ((⇑G.f)^[i] y0))) = G.n (G.n ((⇑G.f)^[l] y0)) →
      (⇑G.f)^[(i + 2) % s] y0 = (⇑G.f)^[i] y0 := by
    intro i l hi hl h
    have h1 := chord_f hp hP hb hmin hc hn hnc (sc_iter i l) h
    have h' : G.e (G.n (G.n ((⇑G.f)^[l] y0))) = G.n (G.n ((⇑G.f)^[i] y0)) := by
      rw [← h, (hp _).1]
    have h2 := chord_f hp hP hb hmin hc hn hnc (sc_iter l i) h'
    rw [per_mod hper, show i + 2 = (i + 1) + 1 by rfl, iterate_succ_apply', iterate_succ_apply',
      h1, h2]
  interval_cases s
  · have hf : G.f y0 = y0 := hper
    have hey : G.e y0 = G.n y0 := by
      have := f_e' (G := G) (G.e y0); rw [(hp _).1, hf] at this
      exact (Equiv.symm_apply_eq _).1 this.symm
    have a1 : G.f (G.e (G.n (G.n y0))) = G.e y0 := by rw [f_e', hey]; simp
    have a2 : G.f (G.e y0) = G.n (G.n y0) := by rw [f_e', nn_eq hc]
    have b1 := sc_f (G := G) (G.e (G.n (G.n y0))); rw [a1] at b1
    have b2 := sc_f (G := G) (G.e y0); rw [a2] at b2
    exact hb _ (b1.trans b2).symm
  · by_cases hch : ∃ i l, i < 2 ∧ l < 2 ∧
        G.e (G.n (G.n ((⇑G.f)^[i] y0))) = G.n (G.n ((⇑G.f)^[l] y0))
    · obtain ⟨i, l, hi, hl, h⟩ := hch
      exact hnc (theta_col hp hP hb hmin hc hn hper hi hl h)
    · have hch' : ∀ i l, i < 2 → l < 2 →
          G.e (G.n (G.n ((⇑G.f)^[i] y0))) ≠ G.n (G.n ((⇑G.f)^[l] y0)) :=
        fun i l hi hl h => hch ⟨i, l, hi, hl, h⟩
      exact hnc (reduce G (faceConf 2) face2_valid
        (dredX_of_dred _ (Conf.spec_of_valid _ face2_valid).k_le FCT.Leaves.face2)
        hP hp hb hmin (faceOcc hp hc hn hper hinj hch'))
  · have hch' : ∀ i l, i < 3 → l < 3 →
        G.e (G.n (G.n ((⇑G.f)^[i] y0))) ≠ G.n (G.n ((⇑G.f)^[l] y0)) := by
      intro i l hi hl h
      have := hinj _ _ (Nat.mod_lt _ (by omega)) hi (turn i l hi hl h)
      omega
    exact hnc (reduce G (faceConf 3) face3_valid
      (dredX_of_dred _ (Conf.spec_of_valid _ face3_valid).k_le FCT.Leaves.face3)
      hP hp hb hmin (faceOcc hp hc hn hper hinj hch'))
  · have hch' : ∀ i l, i < 4 → l < 4 →
        G.e (G.n (G.n ((⇑G.f)^[i] y0))) ≠ G.n (G.n ((⇑G.f)^[l] y0)) := by
      intro i l hi hl h
      have := hinj _ _ (Nat.mod_lt _ (by omega)) hi (turn i l hi hl h)
      omega
    exact hnc (reduce G (faceConf 4) face4_valid
      (dredX_of_dred _ (Conf.spec_of_valid _ face4_valid).k_le FCT.Leaves.face4)
      hP hp hb hmin (faceOcc hp hc hn hper hinj hch'))
end FCT.Map
end

open FCT

theorem OMA.solution : OMA.R_mo_161287_R3_H1_R1.H2 := by
  classical
  rintro ⟨D,inst,e,v,f,⟨he,hp,hb⟩,hn⟩
  by_contra h
  have all : FourColorStatement := by
    apply fourColor_of_noGood
    intro T dec ft G hP plain br cub np mini nc
    letI := Fintype.ofFinite T
    apply h
    refine ⟨T, inferInstance, G.e,G.n,G.f,⟨Equiv.ext G.nfe,hP,br⟩,plain,cub,np,?_,
      Map.face_ge5 plain hP br mini cub np nc,?_⟩
    · rintro ⟨k,h₁,h₂⟩
      exact nc ⟨k,fun x => ⟨h₂ x,h₁ x⟩⟩
    · rintro U fu a b c ⟨h,hp',hb'⟩ pl hl
      let M : FCT.Map U := ⟨a,b,c,fun x => Equiv.congr_fun h x⟩
      obtain ⟨k,hk⟩ := mini U M hp' pl hb' hl
      exact ⟨k,fun x => (hk x).2,fun x => (hk x).1⟩
  let M : FCT.Map D := ⟨e,v,f,fun x => Equiv.congr_fun he x⟩
  obtain ⟨k,hk⟩ := all M hp hb
  exact hn ⟨k,fun x => (hk x).2,fun x => (hk x).1⟩
