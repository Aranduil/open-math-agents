import OMAReductions.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2

namespace R2Sub

open OMA.S_opg_unsolvability_of_word_problem_for_2_knot_complements
open scoped Manifold ContDiff

noncomputable section

def cylAmbient (x y z w R : ℝ → ℝ) (u : E3) : E4 :=
  WithLp.toLp 2 ![x (u 2) + R (u 2) * u 0, y (u 2) + R (u 2) * u 1, z (u 2), w (u 2)]

def cylEmbed (x y z w R : ℝ → ℝ) (q : S2) : E4 :=
  cylAmbient x y z w R q.val

def IsValidCylProfile (x y z w R : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ x ∧ ContDiff ℝ ∞ y ∧ ContDiff ℝ ∞ z ∧ ContDiff ℝ ∞ w ∧ ContDiff ℝ ∞ R ∧
  (∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 < R t) ∧
  (∀ t ∈ Set.Icc (-1 : ℝ) 1, deriv z t ≠ 0 ∨ deriv w t ≠ 0) ∧
  (∀ t₁ ∈ Set.Icc (-1 : ℝ) 1, ∀ t₂ ∈ Set.Icc (-1 : ℝ) 1,
    t₁ < t₂ → z t₁ = z t₂ → w t₁ = w t₂ →
      let ρ₁ := R t₁ * Real.sqrt (1 - t₁ ^ 2)
      let ρ₂ := R t₂ * Real.sqrt (1 - t₂ ^ 2)
      (ρ₁ + ρ₂) ^ 2 < (x t₁ - x t₂) ^ 2 + (y t₁ - y t₂) ^ 2 ∨
      (x t₁ - x t₂) ^ 2 + (y t₁ - y t₂) ^ 2 < (ρ₁ - ρ₂) ^ 2)

def bump (a b c d t : ℝ) : ℝ :=
  Real.smoothTransition ((t - a) / (b - a)) * Real.smoothTransition ((d - t) / (d - c))

def Smax (M : ℕ) : ℝ := 20 * (M : ℝ) + 6
def hSlope (M : ℕ) : ℝ := 4 * ((M : ℝ) + 2)
def sOfU (M : ℕ) (u : ℝ) : ℝ := (Smax M / 2) * (u + 1)
def tj {M : ℕ} (j : Fin M) (s : ℝ) : ℝ := s - (20 * (j.val : ℝ) + 2)

def zp {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (j : Fin M) : ℝ :=
  hSlope M * (20 * (((c j).1.val : ℕ) : ℝ) + 2) + 4 * ((j.val : ℝ) + 1)

def sw {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (j : Fin M) : ℝ :=
  if (c j).2 then 1 else -1

def termX {M : ℕ} (j : Fin M) (s : ℝ) : ℝ :=
  8 * ((j.val : ℝ) + 1) *
      (bump 2 (7/2) (17/2) (46/5) (tj j s) + bump (54/5) (23/2) (33/2) 18 (tj j s)) +
    2 * bump (18/5) (39/10) (33/5) (71/10) (tj j s) +
    2 * bump (129/10) (67/5) (161/10) (82/5) (tj j s)

def termZ {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (j : Fin M) (s : ℝ) : ℝ :=
  (zp c j - hSlope M * s) * bump (73/10) (41/5) (59/5) (127/10) (tj j s)

def termW {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (j : Fin M) (s : ℝ) : ℝ :=
  (10 * sw c j) * (tj j s - 10) * bump 4 (13/2) (27/2) 16 (tj j s)

def termRSub {M : ℕ} (j : Fin M) (s : ℝ) : ℝ :=
  (9 / 10 : ℝ) * bump 2 (7/2) (33/2) 18 (tj j s)

def xS (M : ℕ) (s : ℝ) : ℝ := ∑ j : Fin M, termX j s
def zS {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (s : ℝ) : ℝ := hSlope M * s + ∑ j : Fin M, termZ c j s
def wS {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (s : ℝ) : ℝ := ∑ j : Fin M, termW c j s
def rS (M : ℕ) (s : ℝ) : ℝ := 1 - ∑ j : Fin M, termRSub j s

def scaleU (M : ℕ) (u : ℝ) : ℝ :=
  1 + (1 / Real.sqrt (1 - u ^ 2) - 1) *
    bump (1/2) (3/2) (Smax M - 3/2) (Smax M - 1/2) (sOfU M u)

def profX (M : ℕ) (u : ℝ) : ℝ := xS M (sOfU M u)
def profY (_ : ℕ) (_ : ℝ) : ℝ := 0
def profZ {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (u : ℝ) : ℝ := zS c (sOfU M u)
def profW {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (u : ℝ) : ℝ := wS c (sOfU M u)
def profR (M : ℕ) (u : ℝ) : ℝ := rS M (sOfU M u) * scaleU M u

def ribbonEmbed {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) : S2 → E4 :=
  cylEmbed (profX M) (profY M) (profZ c) (profW c) (profR M)

def LinRels {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) : Set (FreeGroup (Fin (M + 1))) :=
  Set.range fun j : Fin M =>
    FreeGroup.of j.castSucc * FreeGroup.mk [c j] * (FreeGroup.mk [c j] * FreeGroup.of j.succ)⁻¹

def H1 : Prop :=
  ∀ (n : ℕ) (p : Fin n → Fin (n + 1)) (c : Fin n → Fin (n + 1) × Bool),
    2 ≤ n →
    (∀ i, p i ≤ i.castSucc) →
    (∀ i, (c i).1 ≠ p i ∧ (c i).1 ≠ i.succ) →
    let R := Set.range (fun i : Fin n =>
      FreeGroup.of (p i) * FreeGroup.mk [c i] * (FreeGroup.mk [c i] * FreeGroup.of i.succ)⁻¹)
    ∃ (M : ℕ) (c' : Fin M → Fin (M + 1) × Bool),
      4 ≤ M ∧
      (∀ j : Fin M, (c' j).1 ≠ j.castSucc ∧ (c' j).1 ≠ j.succ) ∧
      ∃ (φ : PresentedGroup R →* PresentedGroup (LinRels c'))
        (ψ : PresentedGroup (LinRels c') →* PresentedGroup R),
        Function.LeftInverse ψ φ

def H2 : Prop :=
  ∀ (x y z w R : ℝ → ℝ),
    IsValidCylProfile x y z w R →
    IsSmoothEmbedding (cylEmbed x y z w R)

def H3 : Prop :=
  ∀ (M : ℕ) (c : Fin M → Fin (M + 1) × Bool),
    4 ≤ M →
    (∀ j : Fin M, (c j).1 ≠ j.castSucc ∧ (c j).1 ≠ j.succ) →
    IsValidCylProfile (profX M) (profY M) (profZ c) (profW c) (profR M)

def H4 : Prop :=
  ∀ (M : ℕ) (c : Fin M → Fin (M + 1) × Bool),
    4 ≤ M →
    (∀ j : Fin M, (c j).1 ≠ j.castSucc ∧ (c j).1 ≠ j.succ) →
    ∃ (x₀ : ↥(Set.range (ribbonEmbed c))ᶜ)
      (f : PresentedGroup (LinRels c) →* FundamentalGroup (↥(Set.range (ribbonEmbed c))ᶜ) x₀)
      (ρ : FundamentalGroup (↥(Set.range (ribbonEmbed c))ᶜ) x₀ →* PresentedGroup (LinRels c)),
      Function.LeftInverse ρ f

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 n p c hn hp hc
  obtain ⟨M, c', hM, hc', φ, ψ, hψφ⟩ := h1 n p c hn hp hc
  have he : IsSmoothEmbedding (ribbonEmbed c') :=
    h2 (profX M) (profY M) (profZ c') (profW c') (profR M) (h3 M c' hM hc')
  obtain ⟨x₀, f_lin, ρ_lin, hleft_lin⟩ := h4 M c' hM hc'
  refine ⟨ribbonEmbed c', x₀, he, f_lin.comp φ, ψ.comp ρ_lin, ?_⟩
  intro g
  change ψ (ρ_lin (f_lin (φ g))) = g
  rw [hleft_lin (φ g), hψφ g]

end

end R2Sub

-- Credit: @bigdegenenergy

open OMA.S_opg_unsolvability_of_word_problem_for_2_knot_complements
namespace R2SubH1

open R2Sub

private structure Tour (m : ℕ) (p : Fin m → Fin (m + 1)) where
  v : Fin (2 * m + 1) → Fin (m + 1)
  rep : Fin (m + 1) → Fin (2 * m + 1)
  edge : Fin (2 * m) → Fin m
  dir : Fin (2 * m) → Bool
  hrep : ∀ x : Fin (m + 1), v (rep x) = x
  hstep : ∀ k : Fin (2 * m),
    if dir k then v k.castSucc = p (edge k) ∧ v k.succ = (edge k).succ
    else v k.castSucc = (edge k).succ ∧ v k.succ = p (edge k)
  hfwd : ∀ i : Fin m, ∃ k : Fin (2 * m), edge k = i ∧ dir k = true
  hcollapse : ∀ {G : Type} [Group G] (g : Fin (2 * m + 1) → G) (u : Fin m → G),
    (∀ k : Fin (2 * m),
      let uk := if dir k then u (edge k) else (u (edge k))⁻¹
      g k.castSucc * uk = uk * g k.succ) →
    ∀ j : Fin (2 * m + 1), g j = g (rep (v j))

private lemma exists_tour : ∀ (m : ℕ) (p : Fin m → Fin (m + 1)),
    (∀ i, p i ≤ i.castSucc) → Nonempty (Tour m p) := by
  intro m
  induction m with
  | zero =>
    intro p _
    exact ⟨{
      v := fun _ => 0
      rep := fun _ => 0
      edge := Fin.elim0
      dir := Fin.elim0
      hrep := fun x => by fin_cases x; rfl
      hstep := fun k => Fin.elim0 k
      hfwd := fun i => Fin.elim0 i
      hcollapse := fun g _ _ j => by fin_cases j; rfl }⟩
  | succ m ih =>
    intro p hp
    let p₀ : Fin m → Fin (m + 1) := fun i =>
      ⟨(p i.castSucc).val, Nat.lt_succ_of_le (le_trans (hp i.castSucc) (Nat.le_of_lt i.isLt))⟩
    have hp₀_eq : ∀ i : Fin m, (p₀ i).castSucc = p i.castSucc := fun _ => Fin.ext rfl
    have hp₀ : ∀ i : Fin m, p₀ i ≤ i.castSucc := fun i => hp i.castSucc
    obtain ⟨T⟩ := ih p₀ hp₀
    let uPar : Fin (m + 1) :=
      ⟨(p (Fin.last m)).val, Nat.lt_succ_of_le (hp (Fin.last m))⟩
    have huPar : uPar.castSucc = p (Fin.last m) := Fin.ext rfl
    let idx : ℕ := (T.rep uPar).val
    have hidx : idx ≤ 2 * m := Nat.le_of_lt_succ (T.rep uPar).isLt
    let v' : Fin (2 * (m + 1) + 1) → Fin (m + 2) := fun j =>
      if h1 : j.val ≤ idx then (T.v ⟨j.val, by omega⟩).castSucc
      else if _ : j.val = idx + 1 then Fin.last (m + 1)
      else (T.v ⟨j.val - 2, by omega⟩).castSucc
    let rep' : Fin (m + 2) → Fin (2 * (m + 1) + 1) :=
      Fin.lastCases ⟨idx + 1, by omega⟩ fun x =>
        if (T.rep x).val ≤ idx then ⟨(T.rep x).val, by omega⟩
        else ⟨(T.rep x).val + 2, by omega⟩
    let edge' : Fin (2 * (m + 1)) → Fin (m + 1) := fun k =>
      if h1 : k.val < idx then (T.edge ⟨k.val, by omega⟩).castSucc
      else if _ : k.val = idx then Fin.last m
      else if _ : k.val = idx + 1 then Fin.last m
      else (T.edge ⟨k.val - 2, by omega⟩).castSucc
    let dir' : Fin (2 * (m + 1)) → Bool := fun k =>
      if h1 : k.val < idx then T.dir ⟨k.val, by omega⟩
      else if _ : k.val = idx then true
      else if _ : k.val = idx + 1 then false
      else T.dir ⟨k.val - 2, by omega⟩
    exact ⟨{
      v := v'
      rep := rep'
      edge := edge'
      dir := dir'
      hrep := by
        intro y
        refine Fin.lastCases ?_ ?_ y
        · simp only [rep', Fin.lastCases_last, v']
          have h1 : ¬ (idx + 1 ≤ idx) := by omega
          simp [h1]
        · intro x
          simp only [rep', Fin.lastCases_castSucc]
          split_ifs with hle
          · simp only [v', hle, ↓reduceDIte]
            exact congrArg Fin.castSucc (T.hrep x)
          · have h1 : ¬ ((T.rep x).val + 2 ≤ idx) := by omega
            have h2 : ¬ ((T.rep x).val + 2 = idx + 1) := by omega
            simp only [v', h1, h2, ↓reduceDIte]
            have hsub : (⟨(T.rep x).val + 2 - 2, by omega⟩ : Fin (2 * m + 1)) = T.rep x :=
              Fin.ext (by dsimp; omega)
            rw [hsub, T.hrep x]
      hstep := by
        intro k
        by_cases h1 : k.val < idx
        · have hk1 : k.castSucc.val ≤ idx := by change k.val ≤ idx; omega
          have hk2 : k.succ.val ≤ idx := by change k.val + 1 ≤ idx; omega
          simp only [dir', edge', h1, ↓reduceDIte, v', hk1, hk2]
          have hc1 : (⟨k.castSucc.val, by omega⟩ : Fin (2 * m + 1)) =
              (⟨k.val, by omega⟩ : Fin (2 * m)).castSucc := Fin.ext rfl
          have hc2 : (⟨k.succ.val, by omega⟩ : Fin (2 * m + 1)) =
              (⟨k.val, by omega⟩ : Fin (2 * m)).succ := Fin.ext rfl
          rw [hc1, hc2]
          have hst := T.hstep ⟨k.val, by omega⟩
          cases hdir : T.dir ⟨k.val, by omega⟩ <;> simp only [hdir] at hst ⊢
          · exact ⟨by rw [hst.1]; rfl, by rw [hst.2, hp₀_eq]⟩
          · exact ⟨by rw [hst.1, hp₀_eq], by rw [hst.2]; rfl⟩
        · by_cases h2 : k.val = idx
          · have hk1 : k.castSucc.val ≤ idx := by change k.val ≤ idx; omega
            have hk2a : ¬ (k.succ.val ≤ idx) := by change ¬ (k.val + 1 ≤ idx); omega
            have hk2b : k.succ.val = idx + 1 := by change k.val + 1 = idx + 1; omega
            have hd : dir' k = true := by dsimp only [dir']; rw [dif_neg h1, dif_pos h2]
            have he : edge' k = Fin.last m := by dsimp only [edge']; rw [dif_neg h1, dif_pos h2]
            have hv1 : v' k.castSucc = (T.v ⟨k.castSucc.val, by omega⟩).castSucc := by
              dsimp only [v']; rw [dif_pos hk1]
            have hv2 : v' k.succ = Fin.last (m + 1) := by
              dsimp only [v']; rw [dif_neg hk2a, dif_pos hk2b]
            rw [if_pos hd, he, hv1, hv2]
            have hrep_idx : (⟨k.castSucc.val, by omega⟩ : Fin (2 * m + 1)) = T.rep uPar :=
              Fin.ext h2
            rw [hrep_idx, T.hrep uPar, huPar]
            exact ⟨rfl, rfl⟩
          · by_cases h3 : k.val = idx + 1
            · have hk1a : ¬ (k.castSucc.val ≤ idx) := by change ¬ (k.val ≤ idx); omega
              have hk1b : k.castSucc.val = idx + 1 := h3
              have hk2a : ¬ (k.succ.val ≤ idx) := by change ¬ (k.val + 1 ≤ idx); omega
              have hk2b : ¬ (k.succ.val = idx + 1) := by change ¬ (k.val + 1 = idx + 1); omega
              have hd : dir' k = false := by
                dsimp only [dir']; rw [dif_neg h1, dif_neg h2, dif_pos h3]
              have he : edge' k = Fin.last m := by
                dsimp only [edge']; rw [dif_neg h1, dif_neg h2, dif_pos h3]
              have hv1 : v' k.castSucc = Fin.last (m + 1) := by
                dsimp only [v']; rw [dif_neg hk1a, dif_pos hk1b]
              have hv2 : v' k.succ = (T.v ⟨k.succ.val - 2, by omega⟩).castSucc := by
                dsimp only [v']; rw [dif_neg hk2a, dif_neg hk2b]
              rw [if_neg (by rw [hd]; exact Bool.false_ne_true), he, hv1, hv2]
              have hrep_idx : (⟨k.succ.val - 2, by omega⟩ : Fin (2 * m + 1)) = T.rep uPar :=
                Fin.ext (by dsimp; change k.val + 1 - 2 = idx; omega)
              rw [hrep_idx, T.hrep uPar, huPar]
              exact ⟨rfl, rfl⟩
            · have hk1a : ¬ (k.castSucc.val ≤ idx) := by change ¬ (k.val ≤ idx); omega
              have hk1b : ¬ (k.castSucc.val = idx + 1) := h3
              have hk2a : ¬ (k.succ.val ≤ idx) := by change ¬ (k.val + 1 ≤ idx); omega
              have hk2b : ¬ (k.succ.val = idx + 1) := by change ¬ (k.val + 1 = idx + 1); omega
              simp only [dir', edge', h1, h2, h3, ↓reduceDIte, v', hk1a, hk1b, hk2a, hk2b]
              have hst := T.hstep ⟨k.val - 2, by omega⟩
              have hc1 : (⟨k.castSucc.val - 2, by omega⟩ : Fin (2 * m + 1)) =
                  (⟨k.val - 2, by omega⟩ : Fin (2 * m)).castSucc := Fin.ext rfl
              have hc2 : (⟨k.succ.val - 2, by omega⟩ : Fin (2 * m + 1)) =
                  (⟨k.val - 2, by omega⟩ : Fin (2 * m)).succ :=
                Fin.ext (by dsimp; change k.val + 1 - 2 = k.val - 2 + 1; omega)
              rw [hc1, hc2]
              cases hdir : T.dir ⟨k.val - 2, by omega⟩ <;> simp only [hdir] at hst ⊢
              · exact ⟨by rw [hst.1]; rfl, by rw [hst.2, hp₀_eq]⟩
              · exact ⟨by rw [hst.1, hp₀_eq], by rw [hst.2]; rfl⟩
      hfwd := by
        intro i
        refine Fin.lastCases ?_ ?_ i
        · refine ⟨⟨idx, by omega⟩, ?_, ?_⟩
          · simp [edge']
          · simp [dir']
        · intro i₀
          obtain ⟨k₀, hk₀e, hk₀d⟩ := T.hfwd i₀
          by_cases hlt : k₀.val < idx
          · refine ⟨⟨k₀.val, by omega⟩, ?_, ?_⟩
            · simp [edge', hlt, hk₀e]
            · simp [dir', hlt, hk₀d]
          · refine ⟨⟨k₀.val + 2, by omega⟩, ?_, ?_⟩
            · have h1 : ¬ (k₀.val + 2 < idx) := by omega
              have h2 : ¬ (k₀.val + 2 = idx) := by omega
              have h3 : ¬ (k₀.val + 2 = idx + 1) := by omega
              simp only [edge', h1, h2, h3, ↓reduceDIte]
              have hsub : (⟨k₀.val + 2 - 2, by omega⟩ : Fin (2 * m)) = k₀ :=
                Fin.ext (by dsimp; omega)
              rw [hsub, hk₀e]
            · have h1 : ¬ (k₀.val + 2 < idx) := by omega
              have h2 : ¬ (k₀.val + 2 = idx) := by omega
              have h3 : ¬ (k₀.val + 2 = idx + 1) := by omega
              simp only [dir', h1, h2, h3, ↓reduceDIte]
              have hsub : (⟨k₀.val + 2 - 2, by omega⟩ : Fin (2 * m)) = k₀ :=
                Fin.ext (by dsimp; omega)
              rw [hsub, hk₀d]
      hcollapse := by
        intro G _ g u hrel
        have heq_splice : g ⟨idx + 2, by omega⟩ = g ⟨idx, by omega⟩ := by
          have hr1 := hrel ⟨idx, by omega⟩
          have hr2 := hrel ⟨idx + 1, by omega⟩
          have hd1 : dir' ⟨idx, by omega⟩ = true := by simp [dir']
          have he1 : edge' ⟨idx, by omega⟩ = Fin.last m := by simp [edge']
          have hd2 : dir' ⟨idx + 1, by omega⟩ = false := by
            have h1 : ¬ (idx + 1 < idx) := by omega
            simp [dir', h1]
          have he2 : edge' ⟨idx + 1, by omega⟩ = Fin.last m := by
            have h1 : ¬ (idx + 1 < idx) := by omega
            simp [edge', h1]
          dsimp only at hr1 hr2
          rw [hd1, he1] at hr1
          rw [hd2, he2] at hr2
          simp only [↓reduceIte] at hr1 hr2
          have hc1 : (⟨idx, by omega⟩ : Fin (2 * (m + 1))).castSucc = ⟨idx, by omega⟩ := rfl
          have hs1 : (⟨idx, by omega⟩ : Fin (2 * (m + 1))).succ = ⟨idx + 1, by omega⟩ := rfl
          have hc2 : (⟨idx + 1, by omega⟩ : Fin (2 * (m + 1))).castSucc = ⟨idx + 1, by omega⟩ := rfl
          have hs2 : (⟨idx + 1, by omega⟩ : Fin (2 * (m + 1))).succ = ⟨idx + 2, by omega⟩ := rfl
          rw [hc1, hs1] at hr1
          rw [hc2, hs2] at hr2
          have hr2' : u (Fin.last m) * g ⟨idx + 1, by omega⟩ =
              g ⟨idx + 2, by omega⟩ * u (Fin.last m) := by
            have hmul := congrArg (fun z => u (Fin.last m) * z * u (Fin.last m)) hr2
            simpa [mul_assoc] using hmul
          exact mul_right_cancel (hr2'.symm.trans hr1.symm)
        let g₀ : Fin (2 * m + 1) → G := fun j₀ =>
          if j₀.val ≤ idx then g ⟨j₀.val, by omega⟩ else g ⟨j₀.val + 2, by omega⟩
        let u₀ : Fin m → G := fun i₀ => u i₀.castSucc
        have hg₀_rel : ∀ k₀ : Fin (2 * m),
            let uk := if T.dir k₀ then u₀ (T.edge k₀) else (u₀ (T.edge k₀))⁻¹
            g₀ k₀.castSucc * uk = uk * g₀ k₀.succ := by
          intro k₀
          by_cases hlt : k₀.val < idx
          · have h1 : k₀.castSucc.val ≤ idx := by change k₀.val ≤ idx; omega
            have h2 : k₀.succ.val ≤ idx := by change k₀.val + 1 ≤ idx; omega
            have hr := hrel ⟨k₀.val, by omega⟩
            dsimp only [g₀, u₀] at hr ⊢
            simp only [h1, h2, ↓reduceIte, dir', edge', hlt, ↓reduceDIte] at hr ⊢
            exact hr
          · by_cases heq : k₀.val = idx
            · have h1 : k₀.castSucc.val ≤ idx := by change k₀.val ≤ idx; omega
              have h2 : ¬ (k₀.succ.val ≤ idx) := by change ¬ (k₀.val + 1 ≤ idx); omega
              have hr := hrel ⟨idx + 2, by omega⟩
              have ha : ¬ (idx + 2 < idx) := by omega
              have hb : ¬ (idx + 2 = idx) := by omega
              have hc : ¬ (idx + 2 = idx + 1) := by omega
              dsimp only [g₀, u₀] at hr ⊢
              simp only [h1, h2, ↓reduceIte]
              simp only [dir', edge', ha, hb, hc, ↓reduceDIte] at hr
              have hsub : (⟨idx + 2 - 2, by omega⟩ : Fin (2 * m)) = k₀ := Fin.ext heq.symm
              rw [hsub] at hr
              have hcs : (⟨k₀.castSucc.val, by omega⟩ : Fin (2 * (m + 1) + 1)) =
                  ⟨idx, by omega⟩ := Fin.ext heq
              have hsc : (⟨k₀.succ.val + 2, by omega⟩ : Fin (2 * (m + 1) + 1)) =
                  (⟨idx + 2, by omega⟩ : Fin (2 * (m + 1))).succ :=
                Fin.ext (by dsimp; change k₀.val + 1 + 2 = idx + 2 + 1; omega)
              rw [hcs, ← heq_splice, hsc]
              exact hr
            · have h1 : ¬ (k₀.castSucc.val ≤ idx) := by change ¬ (k₀.val ≤ idx); omega
              have h2 : ¬ (k₀.succ.val ≤ idx) := by change ¬ (k₀.val + 1 ≤ idx); omega
              have hr := hrel ⟨k₀.val + 2, by omega⟩
              have ha : ¬ (k₀.val + 2 < idx) := by omega
              have hb : ¬ (k₀.val + 2 = idx) := by omega
              have hc : ¬ (k₀.val + 2 = idx + 1) := by omega
              dsimp only [g₀, u₀] at hr ⊢
              simp only [h1, h2, ↓reduceIte]
              simp only [dir', edge', ha, hb, hc, ↓reduceDIte] at hr
              have hsub : (⟨k₀.val + 2 - 2, by omega⟩ : Fin (2 * m)) = k₀ :=
                Fin.ext (by dsimp; omega)
              rw [hsub] at hr
              exact hr
        have hcol₀ := T.hcollapse g₀ u₀ hg₀_rel
        have hrep_g₀ : ∀ x : Fin (m + 1), g (rep' x.castSucc) = g₀ (T.rep x) := by
          intro x
          simp only [rep', Fin.lastCases_castSucc, g₀]
          split_ifs <;> rfl
        intro j
        by_cases h1 : j.val ≤ idx
        · simp only [v', h1, ↓reduceDIte, hrep_g₀]
          have hj₀ := hcol₀ ⟨j.val, by omega⟩
          simpa [g₀, h1] using hj₀
        · by_cases h2 : j.val = idx + 1
          · dsimp only [v']
            rw [dif_neg h1, dif_pos h2]
            dsimp only [rep']
            rw [Fin.lastCases_last]
            exact congrArg g (Fin.ext h2)
          · simp only [v', h1, h2, ↓reduceDIte, hrep_g₀]
            have hj₀ := hcol₀ ⟨j.val - 2, by omega⟩
            by_cases h3 : j.val = idx + 2
            · have hle : (⟨j.val - 2, by omega⟩ : Fin (2 * m + 1)).val ≤ idx := by
                change j.val - 2 ≤ idx; omega
              have hlhs : g₀ ⟨j.val - 2, by omega⟩ = g ⟨idx, by omega⟩ := by
                dsimp only [g₀]; rw [if_pos hle]; exact congrArg g (Fin.ext (by dsimp; omega))
              calc g j = g ⟨idx + 2, by omega⟩ := congrArg g (Fin.ext h3)
                _ = g ⟨idx, by omega⟩ := heq_splice
                _ = g₀ ⟨j.val - 2, by omega⟩ := hlhs.symm
                _ = g₀ (T.rep (T.v ⟨j.val - 2, by omega⟩)) := hj₀
            · have hnle : ¬ ((⟨j.val - 2, by omega⟩ : Fin (2 * m + 1)).val ≤ idx) := by
                change ¬ (j.val - 2 ≤ idx); omega
              have hlhs : g₀ ⟨j.val - 2, by omega⟩ = g j := by
                dsimp only [g₀]; rw [if_neg hnle]; exact congrArg g (Fin.ext (by dsimp; omega))
              rw [← hlhs]
              exact hj₀ }⟩

private theorem linearize_tree :
    R2Sub.H1 := by
  intro n p c hn hp hc R
  obtain ⟨T⟩ := exists_tour n p hp
  let c' : Fin (2 * n) → Fin (2 * n + 1) × Bool := fun k =>
    (T.rep (c (T.edge k)).1, if T.dir k then (c (T.edge k)).2 else !(c (T.edge k)).2)
  refine ⟨2 * n, c', by omega, ?_, ?_⟩
  · intro k
    have hst := T.hstep k
    have hci := hc (T.edge k)
    constructor
    · intro hEq
      have hv := congrArg T.v hEq
      dsimp only [c'] at hv
      rw [T.hrep] at hv
      cases hdir : T.dir k <;> simp only [hdir] at hst
      · exact hci.2 (hv.trans hst.1)
      · exact hci.1 (hv.trans hst.1)
    · intro hEq
      have hv := congrArg T.v hEq
      dsimp only [c'] at hv
      rw [T.hrep] at hv
      cases hdir : T.dir k <;> simp only [hdir] at hst
      · exact hci.1 (hv.trans hst.2)
      · exact hci.2 (hv.trans hst.2)
  · let G_tree := PresentedGroup R
    let G_lin := PresentedGroup (LinRels c')
    have hsingle_lift {α H : Type} [Group H] (f : α → H) (q : α × Bool) :
        FreeGroup.lift f (FreeGroup.mk [q]) = if q.2 then f q.1 else (f q.1)⁻¹ := by
      rw [FreeGroup.lift_mk]
      rcases q with ⟨a, b⟩
      cases b <;> simp
    have htree_edge (i : Fin n) :
        let ui := if (c i).2 then (PresentedGroup.of (rels := R) (c i).1)
                  else (PresentedGroup.of (rels := R) (c i).1)⁻¹
        PresentedGroup.of (rels := R) (p i) * ui =
          ui * PresentedGroup.of (rels := R) i.succ := by
      have hm : FreeGroup.of (p i) * FreeGroup.mk [c i] *
          (FreeGroup.mk [c i] * FreeGroup.of i.succ)⁻¹ ∈ R := ⟨i, rfl⟩
      have heq := PresentedGroup.mk_eq_mk_of_mul_inv_mem hm
      have hproj : PresentedGroup.mk R = FreeGroup.lift (PresentedGroup.of (rels := R)) := by
        symm; apply FreeGroup.ext_hom; intro x; rfl
      rw [hproj] at heq
      simpa only [map_mul, FreeGroup.lift_apply_of, hsingle_lift] using heq
    have hψ_rel : ∀ r ∈ LinRels c',
        FreeGroup.lift (fun j : Fin (2 * n + 1) => PresentedGroup.of (rels := R) (T.v j)) r = 1 := by
      rintro _ ⟨k, rfl⟩
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of, hsingle_lift]
      apply mul_inv_eq_one.mpr
      have hst := T.hstep k
      have hte := htree_edge (T.edge k)
      dsimp only [c'] at hte ⊢
      rw [T.hrep]
      rcases Bool.eq_false_or_eq_true (T.dir k) with hdir | hdir
      · simp only [hdir, ↓reduceIte] at hst ⊢
        rw [hst.1, hst.2]
        exact hte
      · rcases Bool.eq_false_or_eq_true (c (T.edge k)).2 with hfl | hfl
        · simp only [hdir, hfl, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at hst hte ⊢
          rw [hst.1, hst.2]
          have hmul := congrArg (fun z => (PresentedGroup.of (rels := R) (c (T.edge k)).1)⁻¹ * z *
              (PresentedGroup.of (rels := R) (c (T.edge k)).1)⁻¹) hte
          simpa [mul_assoc] using hmul.symm
        · simp only [hdir, hfl, ↓reduceIte, Bool.not_false, Bool.false_eq_true] at hst hte ⊢
          rw [hst.1, hst.2]
          have hmul := congrArg (fun z => PresentedGroup.of (rels := R) (c (T.edge k)).1 * z *
              PresentedGroup.of (rels := R) (c (T.edge k)).1) hte
          simpa [mul_assoc] using hmul.symm
    let ψ : G_lin →* G_tree := PresentedGroup.toGroup hψ_rel
    let g_lin : Fin (2 * n + 1) → G_lin := PresentedGroup.of (rels := LinRels c')
    let u_lin : Fin n → G_lin := fun i =>
      if (c i).2 then g_lin (T.rep (c i).1) else (g_lin (T.rep (c i).1))⁻¹
    have hlin_step : ∀ k : Fin (2 * n),
        let uk := if T.dir k then u_lin (T.edge k) else (u_lin (T.edge k))⁻¹
        g_lin k.castSucc * uk = uk * g_lin k.succ := by
      intro k
      have hm : FreeGroup.of k.castSucc * FreeGroup.mk [c' k] *
          (FreeGroup.mk [c' k] * FreeGroup.of k.succ)⁻¹ ∈ LinRels c' := ⟨k, rfl⟩
      have heq := PresentedGroup.mk_eq_mk_of_mul_inv_mem hm
      have hproj : PresentedGroup.mk (LinRels c') = FreeGroup.lift g_lin := by
        symm; apply FreeGroup.ext_hom; intro x; rfl
      rw [hproj] at heq
      simp only [map_mul, FreeGroup.lift_apply_of, hsingle_lift] at heq
      dsimp only [c', u_lin] at heq ⊢
      cases hdir : T.dir k <;> cases hfl : (c (T.edge k)).2 <;>
        simp [hdir, hfl] at heq ⊢ <;> exact heq
    have hcol := T.hcollapse g_lin u_lin hlin_step
    have hφ_rel : ∀ r ∈ R,
        FreeGroup.lift (fun x : Fin (n + 1) => g_lin (T.rep x)) r = 1 := by
      rintro _ ⟨i, rfl⟩
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of, hsingle_lift]
      apply mul_inv_eq_one.mpr
      obtain ⟨k, hke, hkd⟩ := T.hfwd i
      have hst := T.hstep k
      have hls := hlin_step k
      dsimp only at hls
      rw [hkd, hke] at hst hls
      simp only [↓reduceIte] at hst hls
      rw [hcol k.castSucc, hst.1, hcol k.succ, hst.2] at hls
      exact hls
    let φ : G_tree →* G_lin := PresentedGroup.toGroup hφ_rel
    refine ⟨φ, ψ, ?_⟩
    have hcomp : ψ.comp φ = MonoidHom.id G_tree := by
      apply PresentedGroup.ext
      intro x
      change ψ (φ (PresentedGroup.of (rels := R) x)) = PresentedGroup.of (rels := R) x
      rw [PresentedGroup.toGroup.of, PresentedGroup.toGroup.of, T.hrep x]
    intro z
    exact DFunLike.congr_fun hcomp z

end R2SubH1

theorem OMA_sol_1 :
    R2Sub.H1 :=
  R2SubH1.linearize_tree

-- Credit: @bigdegenenergy

open OMA.S_opg_unsolvability_of_word_problem_for_2_knot_complements
namespace R2SubH2

open R2Sub
open scoped Manifold ContDiff

noncomputable section

private def cylRho (R : ℝ → ℝ) (t : ℝ) : ℝ :=
  R t * Real.sqrt (1 - t ^ 2)

private def proj4Lin (i : Fin 4) : E4 →ₗ[ℝ] ℝ where
  toFun v := v i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def proj4 (i : Fin 4) : E4 →L[ℝ] ℝ := (proj4Lin i).toContinuousLinearMap

private lemma sphere_coord2_mem (q : S2) : q.val 2 ∈ Set.Icc (-1 : ℝ) 1 := by
  have hnorm : ‖q.val‖ ^ 2 = 1 := by
    have h1 : ‖q.val‖ = 1 := by
      have hp := q.property
      rwa [Metric.mem_sphere, dist_zero_right] at hp
    rw [h1]; norm_num
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hnorm
  simp only [Real.norm_eq_abs, sq_abs] at hnorm
  have hsq : (q.val 2) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (q.val 0), sq_nonneg (q.val 1)]
  exact abs_le.mp (abs_le_one_iff_mul_self_le_one.mpr (by nlinarith))

private lemma sphere_xy_sq (q : S2) : (q.val 0) ^ 2 + (q.val 1) ^ 2 = 1 - (q.val 2) ^ 2 := by
  have hnorm : ‖q.val‖ ^ 2 = 1 := by
    have h1 : ‖q.val‖ = 1 := by
      have hp := q.property
      rwa [Metric.mem_sphere, dist_zero_right] at hp
    rw [h1]; norm_num
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hnorm
  simp only [Real.norm_eq_abs, sq_abs] at hnorm
  linarith

private lemma cylAmbient_contDiff {x y z w R : ℝ → ℝ}
    (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hz : ContDiff ℝ ∞ z) (hw : ContDiff ℝ ∞ w) (hR : ContDiff ℝ ∞ R) :
    ContDiff ℝ ∞ (cylAmbient x y z w R) := by
  rw [contDiff_euclidean]
  have hc : ∀ j : Fin 3, ContDiff ℝ ∞ (fun u : E3 => u j) :=
    contDiff_euclidean.mp contDiff_id
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun u : E3 => x (u 2) + R (u 2) * u 0)
    exact (hx.comp (hc 2)).add ((hR.comp (hc 2)).mul (hc 0))
  · change ContDiff ℝ ∞ (fun u : E3 => y (u 2) + R (u 2) * u 1)
    exact (hy.comp (hc 2)).add ((hR.comp (hc 2)).mul (hc 1))
  · change ContDiff ℝ ∞ (fun u : E3 => z (u 2))
    exact hz.comp (hc 2)
  · change ContDiff ℝ ∞ (fun u : E3 => w (u 2))
    exact hw.comp (hc 2)

private lemma cylAmbient_fderiv_injective {x y z w R : ℝ → ℝ}
    (hvalid : IsValidCylProfile x y z w R) (u : E3) (hu : u 2 ∈ Set.Icc (-1 : ℝ) 1) :
    Function.Injective (fderiv ℝ (cylAmbient x y z w R) u) := by
  rcases hvalid with ⟨hx, hy, hz, hw, hR, hRpos, hzw, _⟩
  have hE : ContDiff ℝ ∞ (cylAmbient x y z w R) := cylAmbient_contDiff hx hy hz hw hR
  have hdE : DifferentiableAt ℝ (cylAmbient x y z w R) u :=
    hE.contDiffAt.differentiableAt (by simp)
  let L := fderiv ℝ (cylAmbient x y z w R) u
  have hdir (i : Fin 4) (v : E3) :
      HasDerivAt (fun t : ℝ => (cylAmbient x y z w R (u + t • v)) i) ((L v) i) 0 := by
    have hline : HasDerivAt (fun t : ℝ => u + t • v) v 0 := by
      have h1 : HasDerivAt (fun t : ℝ => u + t • v) ((1 : ℝ) • v) 0 :=
        ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
      rwa [one_smul] at h1
    have hu0 : u + (0 : ℝ) • v = u := by rw [zero_smul, add_zero]
    have hcomp1 : HasFDerivAt (⇑(proj4 i) ∘ cylAmbient x y z w R)
        ((proj4 i).comp L) (u + (0 : ℝ) • v) := by
      rw [hu0]
      exact (proj4 i).hasFDerivAt.comp u hdE.hasFDerivAt
    exact hcomp1.comp_hasDerivAt (0 : ℝ) hline
  have hline2 (v : E3) : HasDerivAt (fun t : ℝ => u 2 + t * v 2) (v 2) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t * v 2) (1 * v 2) 0 :=
      (hasDerivAt_id (0 : ℝ)).mul_const (v 2)
    rw [one_mul] at h1
    simpa using h1.const_add (u 2)
  have hL2 (v : E3) : (L v) 2 = deriv z (u 2) * v 2 := by
    have h1 := hdir 2 v
    change HasDerivAt (fun t : ℝ => z (u 2 + t * v 2)) ((L v) 2) 0 at h1
    have hdz : DifferentiableAt ℝ z (u 2) := hz.contDiffAt.differentiableAt (by simp)
    have hdz0 : HasDerivAt z (deriv z (u 2)) (u 2 + (0 : ℝ) * v 2) := by
      simpa using hdz.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => z (u 2 + t * v 2)) (deriv z (u 2) * v 2) 0 :=
      hdz0.comp (0 : ℝ) (hline2 v)
    exact h1.unique h2
  have hL3 (v : E3) : (L v) 3 = deriv w (u 2) * v 2 := by
    have h1 := hdir 3 v
    change HasDerivAt (fun t : ℝ => w (u 2 + t * v 2)) ((L v) 3) 0 at h1
    have hdw : DifferentiableAt ℝ w (u 2) := hw.contDiffAt.differentiableAt (by simp)
    have hdw0 : HasDerivAt w (deriv w (u 2)) (u 2 + (0 : ℝ) * v 2) := by
      simpa using hdw.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => w (u 2 + t * v 2)) (deriv w (u 2) * v 2) 0 :=
      hdw0.comp (0 : ℝ) (hline2 v)
    exact h1.unique h2
  have hL0 (v : E3) (hv2 : v 2 = 0) : (L v) 0 = R (u 2) * v 0 := by
    have h1 := hdir 0 v
    have hfun : (fun t : ℝ => (cylAmbient x y z w R (u + t • v)) 0) =
        (fun t : ℝ => x (u 2) + R (u 2) * (u 0 + t * v 0)) := by
      funext t
      change x (u 2 + t * v 2) + R (u 2 + t * v 2) * (u 0 + t * v 0) = _
      rw [hv2, mul_zero, add_zero]
    rw [hfun] at h1
    have hlin0 : HasDerivAt (fun t : ℝ => u 0 + t * v 0) (v 0) 0 := by
      have hm : HasDerivAt (fun t : ℝ => t * v 0) (1 * v 0) 0 :=
        (hasDerivAt_id (0 : ℝ)).mul_const (v 0)
      rw [one_mul] at hm
      simpa using hm.const_add (u 0)
    have h2 : HasDerivAt (fun t : ℝ => x (u 2) + R (u 2) * (u 0 + t * v 0))
        (R (u 2) * v 0) 0 := by
      simpa using (hlin0.const_mul (R (u 2))).const_add (x (u 2))
    exact h1.unique h2
  have hL1 (v : E3) (hv2 : v 2 = 0) : (L v) 1 = R (u 2) * v 1 := by
    have h1 := hdir 1 v
    have hfun : (fun t : ℝ => (cylAmbient x y z w R (u + t • v)) 1) =
        (fun t : ℝ => y (u 2) + R (u 2) * (u 1 + t * v 1)) := by
      funext t
      change y (u 2 + t * v 2) + R (u 2 + t * v 2) * (u 1 + t * v 1) = _
      rw [hv2, mul_zero, add_zero]
    rw [hfun] at h1
    have hlin1 : HasDerivAt (fun t : ℝ => u 1 + t * v 1) (v 1) 0 := by
      have hm : HasDerivAt (fun t : ℝ => t * v 1) (1 * v 1) 0 :=
        (hasDerivAt_id (0 : ℝ)).mul_const (v 1)
      rw [one_mul] at hm
      simpa using hm.const_add (u 1)
    have h2 : HasDerivAt (fun t : ℝ => y (u 2) + R (u 2) * (u 1 + t * v 1))
        (R (u 2) * v 1) 0 := by
      simpa using (hlin1.const_mul (R (u 2))).const_add (y (u 2))
    exact h1.unique h2
  intro v₁ v₂ hv
  have hsub : L (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
  let v := v₁ - v₂
  have hv2 : v 2 = 0 := by
    rcases hzw (u 2) hu with hdz | hdw
    · have h0 : deriv z (u 2) * v 2 = 0 := by rw [← hL2 v, hsub]; rfl
      exact (mul_eq_zero.mp h0).resolve_left hdz
    · have h0 : deriv w (u 2) * v 2 = 0 := by rw [← hL3 v, hsub]; rfl
      exact (mul_eq_zero.mp h0).resolve_left hdw
  have hR0 : R (u 2) ≠ 0 := ne_of_gt (hRpos (u 2) hu)
  have hv0 : v 0 = 0 := by
    have h0 : R (u 2) * v 0 = 0 := by rw [← hL0 v hv2, hsub]; rfl
    exact (mul_eq_zero.mp h0).resolve_left hR0
  have hv1 : v 1 = 0 := by
    have h0 : R (u 2) * v 1 = 0 := by rw [← hL1 v hv2, hsub]; rfl
    exact (mul_eq_zero.mp h0).resolve_left hR0
  ext j
  have hj : (v₁ - v₂) j = 0 := by
    fin_cases j
    · exact hv0
    · exact hv1
    · exact hv2
  exact sub_eq_zero.mp hj

private theorem cylEmbed_isSmoothEmbedding :
    R2Sub.H2 := by
  intro x y z w R hvalid
  have hvalid' : IsValidCylProfile x y z w R := hvalid
  rcases hvalid with ⟨hx, hy, hz, hw, hR, hRpos, _, hsep⟩
  have hE : ContDiff ℝ ∞ (cylAmbient x y z w R) := cylAmbient_contDiff hx hy hz hw hR
  refine ⟨?_, ?_, ?_⟩
  · have hno_lt : ∀ q₁ q₂ : S2, q₁.val 2 < q₂.val 2 →
        cylEmbed x y z w R q₁ ≠ cylEmbed x y z w R q₂ := by
      intro q₁ q₂ hlt heq
      let t₁ := q₁.val 2
      let t₂ := q₂.val 2
      have ht₁ : t₁ ∈ Set.Icc (-1 : ℝ) 1 := sphere_coord2_mem q₁
      have ht₂ : t₂ ∈ Set.Icc (-1 : ℝ) 1 := sphere_coord2_mem q₂
      have he0 : x t₁ + R t₁ * q₁.val 0 = x t₂ + R t₂ * q₂.val 0 :=
        congrArg (fun p : E4 => p 0) heq
      have he1 : y t₁ + R t₁ * q₁.val 1 = y t₂ + R t₂ * q₂.val 1 :=
        congrArg (fun p : E4 => p 1) heq
      have he2 : z t₁ = z t₂ := congrArg (fun p : E4 => p 2) heq
      have he3 : w t₁ = w t₂ := congrArg (fun p : E4 => p 3) heq
      let a₀ := R t₁ * q₁.val 0
      let a₁ := R t₁ * q₁.val 1
      let b₀ := R t₂ * q₂.val 0
      let b₁ := R t₂ * q₂.val 1
      let ρ₁ := cylRho R t₁
      let ρ₂ := cylRho R t₂
      have hρ₁_nn : 0 ≤ ρ₁ := mul_nonneg (le_of_lt (hRpos t₁ ht₁)) (Real.sqrt_nonneg _)
      have hρ₂_nn : 0 ≤ ρ₂ := mul_nonneg (le_of_lt (hRpos t₂ ht₂)) (Real.sqrt_nonneg _)
      have ha_sq : a₀ ^ 2 + a₁ ^ 2 = ρ₁ ^ 2 := by
        dsimp only [a₀, a₁, ρ₁, cylRho]
        have h1 : 0 ≤ 1 - t₁ ^ 2 := by nlinarith [ht₁.1, ht₁.2]
        calc (R t₁ * q₁.val 0) ^ 2 + (R t₁ * q₁.val 1) ^ 2
            = (R t₁) ^ 2 * ((q₁.val 0) ^ 2 + (q₁.val 1) ^ 2) := by ring
          _ = (R t₁) ^ 2 * (1 - t₁ ^ 2) := by rw [sphere_xy_sq q₁]
          _ = (R t₁) ^ 2 * (Real.sqrt (1 - t₁ ^ 2)) ^ 2 := by rw [Real.sq_sqrt h1]
          _ = (R t₁ * Real.sqrt (1 - t₁ ^ 2)) ^ 2 := by ring
      have hb_sq : b₀ ^ 2 + b₁ ^ 2 = ρ₂ ^ 2 := by
        dsimp only [b₀, b₁, ρ₂, cylRho]
        have h2 : 0 ≤ 1 - t₂ ^ 2 := by nlinarith [ht₂.1, ht₂.2]
        calc (R t₂ * q₂.val 0) ^ 2 + (R t₂ * q₂.val 1) ^ 2
            = (R t₂) ^ 2 * ((q₂.val 0) ^ 2 + (q₂.val 1) ^ 2) := by ring
          _ = (R t₂) ^ 2 * (1 - t₂ ^ 2) := by rw [sphere_xy_sq q₂]
          _ = (R t₂) ^ 2 * (Real.sqrt (1 - t₂ ^ 2)) ^ 2 := by rw [Real.sq_sqrt h2]
          _ = (R t₂ * Real.sqrt (1 - t₂ ^ 2)) ^ 2 := by ring
      have hcs : (a₀ * b₀ + a₁ * b₁) ^ 2 ≤ (ρ₁ * ρ₂) ^ 2 := by
        have hlag : (ρ₁ * ρ₂) ^ 2 - (a₀ * b₀ + a₁ * b₁) ^ 2 =
            (a₀ * b₁ - a₁ * b₀) ^ 2 := by
          calc (ρ₁ * ρ₂) ^ 2 - (a₀ * b₀ + a₁ * b₁) ^ 2
              = ρ₁ ^ 2 * ρ₂ ^ 2 - (a₀ * b₀ + a₁ * b₁) ^ 2 := by ring
            _ = (a₀ ^ 2 + a₁ ^ 2) * (b₀ ^ 2 + b₁ ^ 2) - (a₀ * b₀ + a₁ * b₁) ^ 2 := by
                rw [← ha_sq, ← hb_sq]
            _ = (a₀ * b₁ - a₁ * b₀) ^ 2 := by ring
        have hnn : 0 ≤ (a₀ * b₁ - a₁ * b₀) ^ 2 := sq_nonneg _
        linarith only [hlag, hnn]
      have habs : |a₀ * b₀ + a₁ * b₁| ≤ ρ₁ * ρ₂ := by
        have h1 : |a₀ * b₀ + a₁ * b₁| ≤ |ρ₁ * ρ₂| := sq_le_sq.mp hcs
        rwa [abs_of_nonneg (mul_nonneg hρ₁_nn hρ₂_nn)] at h1
      have hd_eq : (x t₁ - x t₂) ^ 2 + (y t₁ - y t₂) ^ 2 =
          ρ₁ ^ 2 + ρ₂ ^ 2 - 2 * (a₀ * b₀ + a₁ * b₁) := by
        have hx_sub : x t₁ - x t₂ = b₀ - a₀ := by dsimp only [a₀, b₀]; linarith only [he0]
        have hy_sub : y t₁ - y t₂ = b₁ - a₁ := by dsimp only [a₁, b₁]; linarith only [he1]
        calc (x t₁ - x t₂) ^ 2 + (y t₁ - y t₂) ^ 2
            = (b₀ - a₀) ^ 2 + (b₁ - a₁) ^ 2 := by rw [hx_sub, hy_sub]
          _ = (a₀ ^ 2 + a₁ ^ 2) + (b₀ ^ 2 + b₁ ^ 2) - 2 * (a₀ * b₀ + a₁ * b₁) := by ring
          _ = ρ₁ ^ 2 + ρ₂ ^ 2 - 2 * (a₀ * b₀ + a₁ * b₁) := by rw [ha_sq, hb_sq]
      have hbounds := abs_le.mp habs
      have h_upper : (x t₁ - x t₂) ^ 2 + (y t₁ - y t₂) ^ 2 ≤ (cylRho R t₁ + cylRho R t₂) ^ 2 := by
        change (x t₁ - x t₂) ^ 2 + (y t₁ - y t₂) ^ 2 ≤ (ρ₁ + ρ₂) ^ 2
        have hexp : (ρ₁ + ρ₂) ^ 2 = ρ₁ ^ 2 + ρ₂ ^ 2 + 2 * (ρ₁ * ρ₂) := by ring
        have hb1 := hbounds.1
        linarith only [hd_eq, hexp, hb1]
      have h_lower : (cylRho R t₁ - cylRho R t₂) ^ 2 ≤ (x t₁ - x t₂) ^ 2 + (y t₁ - y t₂) ^ 2 := by
        change (ρ₁ - ρ₂) ^ 2 ≤ (x t₁ - x t₂) ^ 2 + (y t₁ - y t₂) ^ 2
        have hexp : (ρ₁ - ρ₂) ^ 2 = ρ₁ ^ 2 + ρ₂ ^ 2 - 2 * (ρ₁ * ρ₂) := by ring
        have hb2 := hbounds.2
        linarith only [hd_eq, hexp, hb2]
      rcases hsep t₁ ht₁ t₂ ht₂ hlt he2 he3 with hout | hin
      · exact lt_irrefl _ (lt_of_le_of_lt h_upper hout)
      · exact lt_irrefl _ (lt_of_lt_of_le hin h_lower)
    intro q₁ q₂ heq
    rcases lt_trichotomy (q₁.val 2) (q₂.val 2) with hlt | he2 | hgt
    · exact (hno_lt q₁ q₂ hlt heq).elim
    · have ht : q₁.val 2 ∈ Set.Icc (-1 : ℝ) 1 := sphere_coord2_mem q₁
      have hR0 : R (q₁.val 2) ≠ 0 := ne_of_gt (hRpos (q₁.val 2) ht)
      have he0 : x (q₁.val 2) + R (q₁.val 2) * q₁.val 0 =
          x (q₂.val 2) + R (q₂.val 2) * q₂.val 0 := congrArg (fun p : E4 => p 0) heq
      have he1 : y (q₁.val 2) + R (q₁.val 2) * q₁.val 1 =
          y (q₂.val 2) + R (q₂.val 2) * q₂.val 1 := congrArg (fun p : E4 => p 1) heq
      rw [← he2] at he0 he1
      have h0 : q₁.val 0 = q₂.val 0 := mul_left_cancel₀ hR0 (by linarith)
      have h1 : q₁.val 1 = q₂.val 1 := mul_left_cancel₀ hR0 (by linarith)
      apply Subtype.ext
      ext j
      fin_cases j
      · exact h0
      · exact h1
      · exact he2
    · exact (hno_lt q₂ q₁ hgt heq.symm).elim
  · exact hE.contMDiff.comp contMDiff_coe_sphere
  · intro q
    have hcomp : mfderiv (𝓡 2) 𝓘(ℝ, E4) (cylEmbed x y z w R) q =
        (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E4) (cylAmbient x y z w R) q.val).comp
          (mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) q) :=
      mfderiv_comp q ((hE.contMDiff).mdifferentiableAt (by simp))
        ((contMDiff_coe_sphere (m := ∞)).mdifferentiableAt (by simp))
    rw [hcomp, mfderiv_eq_fderiv]
    exact (cylAmbient_fderiv_injective hvalid' q.val (sphere_coord2_mem q)).comp
      (injective_mvfderiv_subtypeVal_sphere q)

end

end R2SubH2

theorem OMA_sol_2 :
    R2Sub.H2 :=
  R2SubH2.cylEmbed_isSmoothEmbedding

-- Credit: @bigdegenenergy

open OMA.S_opg_unsolvability_of_word_problem_for_2_knot_complements
namespace R2SubH3

open R2Sub
open scoped ContDiff

noncomputable section

private lemma bump_contDiff (a b c d : ℝ) : ContDiff ℝ ∞ (bump a b c d) := by
  unfold bump
  have h1 : ContDiff ℝ ∞ (fun t : ℝ => (t - a) / (b - a)) :=
    (contDiff_id.sub contDiff_const).div_const (b - a)
  have h2 : ContDiff ℝ ∞ (fun t : ℝ => (d - t) / (d - c)) :=
    (contDiff_const.sub contDiff_id).div_const (d - c)
  exact (Real.smoothTransition.contDiff.comp h1).mul (Real.smoothTransition.contDiff.comp h2)

private lemma bump_nonneg (a b c d t : ℝ) : 0 ≤ bump a b c d t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma bump_le_one (a b c d t : ℝ) : bump a b c d t ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

private lemma bump_eq_zero_of_le {a b c d t : ℝ} (hab : a < b) (ht : t ≤ a) :
    bump a b c d t = 0 := by
  unfold bump
  have h1 : (t - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [Real.smoothTransition.zero_of_nonpos h1, zero_mul]

private lemma bump_eq_zero_of_ge {a b c d t : ℝ} (hcd : c < d) (ht : d ≤ t) :
    bump a b c d t = 0 := by
  unfold bump
  have h2 : (d - t) / (d - c) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [Real.smoothTransition.zero_of_nonpos h2, mul_zero]

private lemma bump_eq_one {a b c d t : ℝ} (hab : a < b) (hcd : c < d) (hbt : b ≤ t) (htc : t ≤ c) :
    bump a b c d t = 1 := by
  unfold bump
  have h1 : 1 ≤ (t - a) / (b - a) := (one_le_div (by linarith)).mpr (by linarith)
  have h2 : 1 ≤ (d - t) / (d - c) := (one_le_div (by linarith)).mpr (by linarith)
  rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, mul_one]

private lemma bump_pos {a b c d t : ℝ} (hab : a < b) (hcd : c < d) (hat : a < t) (htd : t < d) :
    0 < bump a b c d t := by
  unfold bump
  have h1 : 0 < (t - a) / (b - a) := div_pos (by linarith) (by linarith)
  have h2 : 0 < (d - t) / (d - c) := div_pos (by linarith) (by linarith)
  exact mul_pos (Real.smoothTransition.pos_of_pos h1) (Real.smoothTransition.pos_of_pos h2)

private lemma sw_ne_zero {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (j : Fin M) : sw c j ≠ 0 := by
  unfold sw; split_ifs <;> norm_num

private lemma abs_sw {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (j : Fin M) : |sw c j| = 1 := by
  unfold sw; split_ifs <;> norm_num

private lemma sum_eq_single_of_window {M : ℕ} {s : ℝ} (f : Fin M → ℝ)
    (hzero : ∀ k : Fin M, tj k s ≤ 2 ∨ 18 ≤ tj k s → f k = 0)
    (j : Fin M) (hlo : 0 ≤ tj j s) (hhi : tj j s ≤ 20) :
    ∑ k : Fin M, f k = f j := by
  apply Finset.sum_eq_single j
  · intro k _ hkj
    apply hzero k
    have hne : k.val ≠ j.val := fun h => hkj (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · right
      have h1 : (1 : ℝ) ≤ (j.val : ℝ) - (k.val : ℝ) := by
        have : k.val + 1 ≤ j.val := hlt
        have : ((k.val : ℝ) + 1) ≤ (j.val : ℝ) := by exact_mod_cast this
        linarith
      unfold tj at hlo ⊢
      nlinarith
    · left
      have h1 : (1 : ℝ) ≤ (k.val : ℝ) - (j.val : ℝ) := by
        have : j.val + 1 ≤ k.val := hgt
        have : ((j.val : ℝ) + 1) ≤ (k.val : ℝ) := by exact_mod_cast this
        linarith
      unfold tj at hhi ⊢
      nlinarith
  · intro hj; exact (hj (Finset.mem_univ j)).elim

private lemma exists_window_or_outside {M : ℕ} (s : ℝ) :
    (∀ k : Fin M, tj k s ≤ 2 ∨ 18 ≤ tj k s) ∨ (∃ j : Fin M, 2 < tj j s ∧ tj j s < 18) := by
  by_cases h : ∃ j : Fin M, 2 < tj j s ∧ tj j s < 18
  · exact Or.inr h
  · left
    intro k
    by_contra hnk
    exact h ⟨k, lt_of_not_ge fun h1 => hnk (Or.inl h1), lt_of_not_ge fun h2 => hnk (Or.inr h2)⟩

private lemma termX_zero {M : ℕ} (k : Fin M) (s : ℝ) (h : tj k s ≤ 2 ∨ 18 ≤ tj k s) : termX k s = 0 := by
  unfold termX
  rcases h with hle | hge
  · rw [bump_eq_zero_of_le (by norm_num) hle,
        bump_eq_zero_of_le (by norm_num) (by linarith),
        bump_eq_zero_of_le (by norm_num) (by linarith),
        bump_eq_zero_of_le (by norm_num) (by linarith)]
    ring
  · rw [bump_eq_zero_of_ge (by norm_num) (by linarith),
        bump_eq_zero_of_ge (by norm_num) hge,
        bump_eq_zero_of_ge (by norm_num) (by linarith),
        bump_eq_zero_of_ge (by norm_num) (by linarith)]
    ring

private lemma termZ_zero {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (k : Fin M) (s : ℝ)
    (h : tj k s ≤ 73/10 ∨ 127/10 ≤ tj k s) : termZ c k s = 0 := by
  unfold termZ
  rcases h with hle | hge
  · rw [bump_eq_zero_of_le (by norm_num) hle, mul_zero]
  · rw [bump_eq_zero_of_ge (by norm_num) hge, mul_zero]

private lemma termW_zero {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (k : Fin M) (s : ℝ)
    (h : tj k s ≤ 4 ∨ 16 ≤ tj k s) : termW c k s = 0 := by
  unfold termW
  rcases h with hle | hge
  · rw [bump_eq_zero_of_le (by norm_num) hle, mul_zero]
  · rw [bump_eq_zero_of_ge (by norm_num) hge, mul_zero]

private lemma termRSub_zero {M : ℕ} (k : Fin M) (s : ℝ) (h : tj k s ≤ 2 ∨ 18 ≤ tj k s) :
    termRSub k s = 0 := by
  unfold termRSub
  rcases h with hle | hge
  · rw [bump_eq_zero_of_le (by norm_num) hle, mul_zero]
  · rw [bump_eq_zero_of_ge (by norm_num) hge, mul_zero]

private lemma xS_eq_termX {M : ℕ} (j : Fin M) (s : ℝ) (h0 : 0 ≤ tj j s) (h20 : tj j s ≤ 20) :
    xS M s = termX j s :=
  sum_eq_single_of_window (fun k => termX k s) (fun k hk => termX_zero k s hk) j h0 h20

private lemma zS_eq_single {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (j : Fin M) (s : ℝ)
    (h0 : 0 ≤ tj j s) (h20 : tj j s ≤ 20) :
    zS c s = hSlope M * s + termZ c j s := by
  unfold zS
  congr 1
  exact sum_eq_single_of_window (fun k => termZ c k s)
    (fun k hk => termZ_zero c k s (hk.imp (fun h => by linarith) (fun h => by linarith))) j h0 h20

private lemma wS_eq_termW {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (j : Fin M) (s : ℝ)
    (h0 : 0 ≤ tj j s) (h20 : tj j s ≤ 20) :
    wS c s = termW c j s :=
  sum_eq_single_of_window (fun k => termW c k s)
    (fun k hk => termW_zero c k s (hk.imp (fun h => by linarith) (fun h => by linarith))) j h0 h20

private lemma rS_eq_single {M : ℕ} (j : Fin M) (s : ℝ) (h0 : 0 ≤ tj j s) (h20 : tj j s ≤ 20) :
    rS M s = 1 - termRSub j s := by
  unfold rS
  congr 1
  exact sum_eq_single_of_window (fun k => termRSub k s) (fun k hk => termRSub_zero k s hk) j h0 h20

private lemma rS_bounds (M : ℕ) (s : ℝ) : 1 / 10 ≤ rS M s ∧ rS M s ≤ 1 := by
  rcases exists_window_or_outside (M := M) s with hout | ⟨j, hj1, hj2⟩
  · have hsum : ∑ k : Fin M, termRSub k s = 0 :=
      Finset.sum_eq_zero fun k _ => termRSub_zero k s (hout k)
    unfold rS; rw [hsum]; constructor <;> norm_num
  · rw [rS_eq_single j s (by linarith) (by linarith)]
    unfold termRSub
    have hb0 := bump_nonneg 2 (7/2) (33/2) 18 (tj j s)
    have hb1 := bump_le_one 2 (7/2) (33/2) 18 (tj j s)
    constructor <;> linarith

private lemma scaleU_ge_one (M : ℕ) (hM : 4 ≤ M) {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    1 ≤ scaleU M u := by
  have hS : (86 : ℝ) ≤ Smax M := by
    unfold Smax
    have : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  unfold scaleU
  set b := bump (1/2) (3/2) (Smax M - 3/2) (Smax M - 1/2) (sOfU M u)
  by_cases hend : u = -1 ∨ u = 1
  · rcases hend with rfl | rfl
    · have hs0 : sOfU M (-1) = 0 := by unfold sOfU; ring
      have hb0 : b = 0 := by
        dsimp only [b]; rw [hs0]; exact bump_eq_zero_of_le (by norm_num) (by norm_num)
      rw [hb0, mul_zero, add_zero]
    · have hs1 : sOfU M 1 = Smax M := by unfold sOfU; ring
      have hb0 : b = 0 := by
        dsimp only [b]; rw [hs1]; exact bump_eq_zero_of_ge (by linarith) (by linarith)
      rw [hb0, mul_zero, add_zero]
  · have hlt1 : -1 < u := lt_of_le_of_ne hu.1 (fun h => hend (Or.inl h.symm))
    have hlt2 : u < 1 := lt_of_le_of_ne hu.2 (fun h => hend (Or.inr h))
    have h1 : 0 < 1 - u ^ 2 := by nlinarith
    have h2 : 1 - u ^ 2 ≤ 1 := by nlinarith [sq_nonneg u]
    have hsq_pos : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr h1
    have hsq_le : Real.sqrt (1 - u ^ 2) ≤ 1 := by
      calc Real.sqrt (1 - u ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h2
        _ = 1 := Real.sqrt_one
    have hinv : 1 ≤ 1 / Real.sqrt (1 - u ^ 2) := (one_le_div hsq_pos).mpr hsq_le
    have hb_nn : 0 ≤ b := bump_nonneg _ _ _ _ _
    nlinarith

private lemma rho_le_rS (M : ℕ) {u : ℝ} (_hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    profR M u * Real.sqrt (1 - u ^ 2) ≤ rS M (sOfU M u) := by
  unfold profR scaleU
  set b := bump (1/2) (3/2) (Smax M - 3/2) (Smax M - 1/2) (sOfU M u)
  set sq := Real.sqrt (1 - u ^ 2)
  have hr_nn : 0 ≤ rS M (sOfU M u) := by linarith [(rS_bounds M (sOfU M u)).1]
  by_cases hsq0 : sq = 0
  · rw [hsq0, mul_zero]; exact hr_nn
  · have hsq_pos : 0 < sq := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hsq0)
    have hsq_le : sq ≤ 1 := by
      calc Real.sqrt (1 - u ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u])
        _ = 1 := Real.sqrt_one
    have hb_le : b ≤ 1 := bump_le_one _ _ _ _ _
    have hcalc : (1 + (1 / sq - 1) * b) * sq = sq + (1 - sq) * b := by
      field_simp [hsq0]
    have hle1 : (1 + (1 / sq - 1) * b) * sq ≤ 1 := by
      rw [hcalc]; nlinarith
    calc rS M (sOfU M u) * (1 + (1 / sq - 1) * b) * sq
        = rS M (sOfU M u) * ((1 + (1 / sq - 1) * b) * sq) := by ring
      _ ≤ rS M (sOfU M u) * 1 := mul_le_mul_of_nonneg_left hle1 hr_nn
      _ = rS M (sOfU M u) := mul_one _

private lemma rho_eq_rS_of_mid (M : ℕ) (hM : 4 ≤ M) {u : ℝ}
    (hs1 : 3 / 2 ≤ sOfU M u) (hs2 : sOfU M u ≤ Smax M - 3 / 2) :
    profR M u * Real.sqrt (1 - u ^ 2) = rS M (sOfU M u) := by
  have hS : (86 : ℝ) ≤ Smax M := by
    unfold Smax
    have : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hu1 : -1 < u := by
    unfold sOfU at hs1
    by_contra hle
    have hle' : u ≤ -1 := le_of_not_gt hle
    have : (Smax M / 2) * (u + 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith only [hS]) (by linarith only [hle'])
    linarith only [hs1, this]
  have hu2 : u < 1 := by
    unfold sOfU at hs2
    by_contra hge
    have hge' : 1 ≤ u := le_of_not_gt hge
    have : Smax M ≤ (Smax M / 2) * (u + 1) := by nlinarith only [hS, hge']
    linarith only [hs2, this]
  have hsq_pos : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr (by nlinarith only [hu1, hu2])
  unfold profR scaleU
  rw [bump_eq_one (by norm_num) (by linarith only [hS]) hs1 hs2, mul_one, add_sub_cancel]
  field_simp [ne_of_gt hsq_pos]

private lemma scaleU_contDiff (M : ℕ) (hM : 4 ≤ M) : ContDiff ℝ ∞ (scaleU M) := by
  have hS : (86 : ℝ) ≤ Smax M := by
    unfold Smax
    have : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hs_cd : ContDiff ℝ ∞ (sOfU M) :=
    contDiff_const.mul (contDiff_id.add contDiff_const)
  have hb_cd : ContDiff ℝ ∞ (fun u => bump (1/2) (3/2) (Smax M - 3/2) (Smax M - 1/2) (sOfU M u)) :=
    (bump_contDiff _ _ _ _).comp hs_cd
  rw [contDiff_iff_contDiffAt]
  intro u₀
  by_cases hmid : |u₀| < 1 - 1 / (2 * Smax M)
  · have hpos_eps : 0 < 1 / (2 * Smax M) := by positivity
    have hu_lt1 : |u₀| < 1 := lt_trans hmid (by linarith only [hpos_eps])
    have hbounds1 := abs_lt.mp hu_lt1
    have h1_pos : 0 < 1 - u₀ ^ 2 := by nlinarith only [hbounds1.1, hbounds1.2]
    have h1 : 1 - u₀ ^ 2 ≠ 0 := ne_of_gt h1_pos
    have hpoly : ContDiffAt ℝ ∞ (fun u : ℝ => 1 - u ^ 2) u₀ :=
      contDiffAt_const.sub (contDiffAt_id.pow 2)
    have hsqrt : ContDiffAt ℝ ∞ (fun u : ℝ => Real.sqrt (1 - u ^ 2)) u₀ :=
      (Real.contDiffAt_sqrt h1).comp u₀ hpoly
    have hsqrt_ne : Real.sqrt (1 - u₀ ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1_pos)
    have hinv : ContDiffAt ℝ ∞ (fun u : ℝ => 1 / Real.sqrt (1 - u ^ 2) - 1) u₀ :=
      (contDiffAt_const.div hsqrt hsqrt_ne).sub contDiffAt_const
    exact contDiffAt_const.add (hinv.mul hb_cd.contDiffAt)
  · have hmid' : 1 - 1 / (2 * Smax M) ≤ |u₀| := le_of_not_gt hmid
    have h_ev : (fun _ : ℝ => (1 : ℝ)) =ᶠ[nhds u₀] scaleU M := by
      rcases le_or_gt (1 - 1 / (2 * Smax M)) u₀ with hhi | hlo
      · have hopen : IsOpen {u : ℝ | 1 - 1 / Smax M < u} := isOpen_lt continuous_const continuous_id
        have hu₀_in : u₀ ∈ {u : ℝ | 1 - 1 / Smax M < u} := by
          change 1 - 1 / Smax M < u₀
          have : 1 / (2 * Smax M) < 1 / Smax M :=
            div_lt_div_of_pos_left one_pos (by linarith) (by linarith)
          linarith
        filter_upwards [hopen.mem_nhds hu₀_in] with u hu
        change 1 - 1 / Smax M < u at hu
        have hge : Smax M - 1 / 2 ≤ sOfU M u := by
          unfold sOfU
          have hmul : (Smax M / 2) * (2 - 1 / Smax M) < (Smax M / 2) * (u + 1) :=
            mul_lt_mul_of_pos_left (by linarith) (by linarith)
          have hsimp : (Smax M / 2) * (2 - 1 / Smax M) = Smax M - 1 / 2 := by
            field_simp [show Smax M ≠ 0 by linarith]
          linarith
        change (1 : ℝ) = 1 + (1 / Real.sqrt (1 - u ^ 2) - 1) *
          bump (1 / 2) (3 / 2) (Smax M - 3 / 2) (Smax M - 1 / 2) (sOfU M u)
        rw [bump_eq_zero_of_ge (by linarith) hge, mul_zero, add_zero]
      · have hle : u₀ ≤ -(1 - 1 / (2 * Smax M)) := by
          rcases abs_cases u₀ with ⟨hueq, _⟩ | ⟨hueq, _⟩ <;> linarith only [hmid', hlo, hueq]
        have hopen : IsOpen {u : ℝ | u < -1 + 1 / Smax M} := isOpen_lt continuous_id continuous_const
        have hu₀_in : u₀ ∈ {u : ℝ | u < -1 + 1 / Smax M} := by
          change u₀ < -1 + 1 / Smax M
          have : 1 / (2 * Smax M) < 1 / Smax M :=
            div_lt_div_of_pos_left one_pos (by linarith) (by linarith)
          linarith
        filter_upwards [hopen.mem_nhds hu₀_in] with u hu
        change u < -1 + 1 / Smax M at hu
        have hle' : sOfU M u ≤ 1 / 2 := by
          unfold sOfU
          have hmul : (Smax M / 2) * (u + 1) < (Smax M / 2) * (1 / Smax M) :=
            mul_lt_mul_of_pos_left (by linarith) (by linarith)
          have hsimp : (Smax M / 2) * (1 / Smax M) = 1 / 2 := by
            field_simp [show Smax M ≠ 0 by linarith]
          linarith
        change (1 : ℝ) = 1 + (1 / Real.sqrt (1 - u ^ 2) - 1) *
          bump (1 / 2) (3 / 2) (Smax M - 3 / 2) (Smax M - 1 / 2) (sOfU M u)
        rw [bump_eq_zero_of_le (by norm_num) hle', mul_zero, add_zero]
    exact contDiffAt_const.congr_of_eventuallyEq h_ev.symm

private lemma prof_contDiff (M : ℕ) (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool) :
    ContDiff ℝ ∞ (profX M) ∧ ContDiff ℝ ∞ (profY M) ∧ ContDiff ℝ ∞ (profZ c) ∧
      ContDiff ℝ ∞ (profW c) ∧ ContDiff ℝ ∞ (profR M) := by
  have hs : ContDiff ℝ ∞ (sOfU M) := contDiff_const.mul (contDiff_id.add contDiff_const)
  have htj : ∀ j : Fin M, ContDiff ℝ ∞ (fun u => tj j (sOfU M u)) :=
    fun j => hs.sub contDiff_const
  refine ⟨?_, contDiff_const, ?_, ?_, ?_⟩
  · unfold profX xS termX
    apply ContDiff.sum; intro j _
    exact ((contDiff_const.mul (((bump_contDiff _ _ _ _).comp (htj j)).add
      ((bump_contDiff _ _ _ _).comp (htj j)))).add
      (contDiff_const.mul ((bump_contDiff _ _ _ _).comp (htj j)))).add
      (contDiff_const.mul ((bump_contDiff _ _ _ _).comp (htj j)))
  · unfold profZ zS termZ
    refine (contDiff_const.mul hs).add (ContDiff.sum fun j _ => ?_)
    exact (contDiff_const.sub (contDiff_const.mul hs)).mul ((bump_contDiff _ _ _ _).comp (htj j))
  · unfold profW wS termW
    apply ContDiff.sum; intro j _
    exact (contDiff_const.mul ((htj j).sub contDiff_const)).mul ((bump_contDiff _ _ _ _).comp (htj j))
  · unfold profR rS termRSub
    refine (contDiff_const.sub (ContDiff.sum fun j _ => ?_)).mul (scaleU_contDiff M hM)
    exact contDiff_const.mul ((bump_contDiff _ _ _ _).comp (htj j))

private lemma profR_pos (M : ℕ) (hM : 4 ≤ M) (u : ℝ) (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    0 < profR M u := by
  unfold profR
  have hr := (rS_bounds M (sOfU M u)).1
  have hs := scaleU_ge_one M hM hu
  nlinarith

private lemma deriv_profZ_or_profW (M : ℕ) (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool)
    (u₀ : ℝ) (_ : u₀ ∈ Set.Icc (-1 : ℝ) 1) :
    deriv (profZ c) u₀ ≠ 0 ∨ deriv (profW c) u₀ ≠ 0 := by
  have hS : (86 : ℝ) ≤ Smax M := by
    unfold Smax
    have : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hH : (24 : ℝ) ≤ hSlope M := by
    unfold hSlope
    have : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  by_cases hw : ∃ j : Fin M, 13 / 2 < tj j (sOfU M u₀) ∧ tj j (sOfU M u₀) < 27 / 2
  · right
    rcases hw with ⟨j, hj1, hj2⟩
    let U : Set ℝ := {u | 13 / 2 < tj j (sOfU M u) ∧ tj j (sOfU M u) < 27 / 2}
    have hct : Continuous (fun u => tj j (sOfU M u)) := by
      unfold tj sOfU; continuity
    have hUopen : IsOpen U :=
      (isOpen_lt continuous_const hct).inter (isOpen_lt hct continuous_const)
    let cW : ℝ := (Smax M / 2) - (20 * (j.val : ℝ) + 12)
    let linW : ℝ → ℝ := fun u => (10 * sw c j) * ((Smax M / 2) * u + cW)
    have hev : profW c =ᶠ[nhds u₀] linW := by
      filter_upwards [hUopen.mem_nhds ⟨hj1, hj2⟩] with u ⟨hu1, hu2⟩
      change wS c (sOfU M u) = linW u
      rw [wS_eq_termW c j (sOfU M u) (by linarith) (by linarith)]
      unfold termW
      rw [bump_eq_one (by norm_num) (by norm_num) (le_of_lt hu1) (le_of_lt hu2), mul_one]
      dsimp only [linW, cW]; unfold tj sOfU; ring
    have hder_lin : HasDerivAt linW ((10 * sw c j) * (Smax M / 2)) u₀ := by
      dsimp only [linW]
      have h1 : HasDerivAt (fun u : ℝ => (Smax M / 2) * u + cW) (Smax M / 2) u₀ := by
        simpa using ((hasDerivAt_id u₀).const_mul (Smax M / 2)).add_const cW
      simpa [mul_assoc] using h1.const_mul (10 * sw c j)
    have hder : HasDerivAt (profW c) ((10 * sw c j) * (Smax M / 2)) u₀ :=
      hder_lin.congr_of_eventuallyEq hev
    rw [hder.deriv]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (sw_ne_zero c j)) (by linarith)
  · left
    let U : Set ℝ := ⋂ j : Fin M, {u | tj j (sOfU M u) < 73 / 10 ∨ 127 / 10 < tj j (sOfU M u)}
    have hUopen : IsOpen U := by
      apply isOpen_iInter_of_finite; intro j
      have hct : Continuous (fun u => tj j (sOfU M u)) := by unfold tj sOfU; continuity
      exact (isOpen_lt hct continuous_const).union (isOpen_lt continuous_const hct)
    have hu₀U : u₀ ∈ U := by
      rw [Set.mem_iInter]; intro j
      change tj j (sOfU M u₀) < 73 / 10 ∨ 127 / 10 < tj j (sOfU M u₀)
      by_contra hnj
      apply hw
      exact ⟨j, by linarith [not_or.mp hnj], by linarith [not_or.mp hnj]⟩
    let cZ : ℝ := hSlope M * (Smax M / 2)
    let linZ : ℝ → ℝ := fun u => cZ * u + cZ
    have hev : profZ c =ᶠ[nhds u₀] linZ := by
      filter_upwards [hUopen.mem_nhds hu₀U] with u hu
      rw [Set.mem_iInter] at hu
      change hSlope M * sOfU M u + ∑ j : Fin M, termZ c j (sOfU M u) = linZ u
      have hsum : ∑ j : Fin M, termZ c j (sOfU M u) = 0 := by
        apply Finset.sum_eq_zero; intro j _
        apply termZ_zero
        rcases hu j with h1 | h2
        · exact Or.inl (le_of_lt h1)
        · exact Or.inr (le_of_lt h2)
      rw [hsum, add_zero]
      dsimp only [linZ, cZ]; unfold sOfU; ring
    have hder_lin : HasDerivAt linZ cZ u₀ := by
      dsimp only [linZ]
      simpa using ((hasDerivAt_id u₀).const_mul cZ).add_const cZ
    have hder : HasDerivAt (profZ c) cZ u₀ :=
      hder_lin.congr_of_eventuallyEq hev
    rw [hder.deriv]
    dsimp only [cZ]; positivity

private lemma zp_injective {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) : Function.Injective (zp c) := by
  intro j₁ j₂ heq
  unfold zp at heq
  have hH : 4 * ((M : ℝ) + 2) = hSlope M := rfl
  have hj1_lt : 4 * ((j₁.val : ℝ) + 1) < hSlope M := by
    have : (j₁.val : ℝ) < (M : ℝ) := by exact_mod_cast j₁.isLt
    linarith
  have hj2_lt : 4 * ((j₂.val : ℝ) + 1) < hSlope M := by
    have : (j₂.val : ℝ) < (M : ℝ) := by exact_mod_cast j₂.isLt
    linarith
  have hv_eq : (c j₁).1.val = (c j₂).1.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (((c j₁).1.val : ℕ) : ℝ) + 1 ≤ (((c j₂).1.val : ℕ) : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hlt)
      nlinarith
    · have h1 : (((c j₂).1.val : ℕ) : ℝ) + 1 ≤ (((c j₁).1.val : ℕ) : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hgt)
      nlinarith
  rw [hv_eq] at heq
  have hval : (j₁.val : ℝ) = (j₂.val : ℝ) := by linarith
  exact Fin.ext (by exact_mod_cast hval)

private lemma wS_ne_zero_window {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) {s : ℝ} (hw : wS c s ≠ 0) :
    ∃ j : Fin M, 4 < tj j s ∧ tj j s < 16 ∧ tj j s ≠ 10 := by
  by_contra hall
  apply hw
  unfold wS
  apply Finset.sum_eq_zero; intro j _
  by_cases h416 : 4 < tj j s ∧ tj j s < 16
  · have h10 : tj j s = 10 := by
      by_contra hne
      exact hall ⟨j, h416.1, h416.2, hne⟩
    unfold termW; rw [h10]; ring
  · apply termW_zero
    by_contra hnot
    exact h416 ⟨lt_of_not_ge fun h1 => hnot (Or.inl h1), lt_of_not_ge fun h2 => hnot (Or.inr h2)⟩

private lemma wS_eq_zero_cases {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) {s : ℝ} (hw : wS c s = 0) :
    (∀ j : Fin M, tj j s ≤ 4 ∨ 16 ≤ tj j s) ∨ (∃ j : Fin M, tj j s = 10) := by
  by_cases hex : ∃ j : Fin M, 4 < tj j s ∧ tj j s < 16
  · right
    rcases hex with ⟨j, hj1, hj2⟩
    refine ⟨j, ?_⟩
    rw [wS_eq_termW c j s (by linarith) (by linarith)] at hw
    unfold termW at hw
    have hb : 0 < bump 4 (13/2) (27/2) 16 (tj j s) :=
      bump_pos (by norm_num) (by norm_num) hj1 hj2
    have hsw : 10 * sw c j ≠ 0 := mul_ne_zero (by norm_num) (sw_ne_zero c j)
    rcases mul_eq_zero.mp hw with h1 | h2
    · rcases mul_eq_zero.mp h1 with h1a | h1b
      · exact (hsw h1a).elim
      · linarith
    · linarith
  · left
    intro j
    by_contra hnot
    exact hex ⟨j, lt_of_not_ge fun h1 => hnot (Or.inl h1), lt_of_not_ge fun h2 => hnot (Or.inr h2)⟩

private lemma ribbon_nested_eval {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool)
    {u_bal u_pl : ℝ} (j : Fin M)
    (hbal_out : ∀ k : Fin M, tj k (sOfU M u_bal) ≤ 4 ∨ 16 ≤ tj k (sOfU M u_bal))
    (hpl : tj j (sOfU M u_pl) = 10)
    (hz : zS c (sOfU M u_bal) = zS c (sOfU M u_pl)) :
    profX M u_bal = 0 ∧ profX M u_pl = 0 ∧
      profR M u_bal * Real.sqrt (1 - u_bal ^ 2) = 1 ∧
      profR M u_pl * Real.sqrt (1 - u_pl ^ 2) = 1 / 10 := by
  let s_bal := sOfU M u_bal
  let s_pl := sOfU M u_pl
  have hH_pos : 0 < hSlope M := by unfold hSlope; positivity
  have hz_bal : zS c s_bal = hSlope M * s_bal := by
    unfold zS
    have hsum : ∑ k : Fin M, termZ c k s_bal = 0 :=
      Finset.sum_eq_zero fun k _ => termZ_zero c k s_bal
        ((hbal_out k).imp (fun h => by linarith) (fun h => by linarith))
    rw [hsum, add_zero]
  have hz_pl : zS c s_pl = zp c j := by
    rw [zS_eq_single c j s_pl (by linarith) (by linarith)]
    unfold termZ
    rw [hpl, bump_eq_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    ring
  have hs_bal_eq : hSlope M * s_bal = zp c j := by linarith
  have hj_pos : 0 < 4 * ((j.val : ℝ) + 1) := by positivity
  have hj_lt : 4 * ((j.val : ℝ) + 1) < hSlope M := by
    unfold hSlope
    have : (j.val : ℝ) < (M : ℝ) := by exact_mod_cast j.isLt
    linarith
  have hs_bal_lo : 20 * (((c j).1.val : ℕ) : ℝ) + 2 < s_bal := by
    unfold zp at hs_bal_eq; nlinarith
  have hs_bal_hi : s_bal < 20 * (((c j).1.val : ℕ) : ℝ) + 3 := by
    unfold zp at hs_bal_eq; nlinarith
  have hbal_218 : ∀ k : Fin M, tj k s_bal ≤ 2 ∨ 18 ≤ tj k s_bal := by
    intro k
    unfold tj
    by_cases hlt : k.val < (c j).1.val
    · right
      have : ((k.val : ℝ) + 1) ≤ (((c j).1.val : ℕ) : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hlt)
      linarith
    · left
      have : (((c j).1.val : ℕ) : ℝ) ≤ (k.val : ℝ) := by
        exact_mod_cast (Nat.le_of_not_lt hlt)
      linarith
  have hx_bal : profX M u_bal = 0 := by
    change ∑ k : Fin M, termX k s_bal = 0
    exact Finset.sum_eq_zero fun k _ => termX_zero k s_bal (hbal_218 k)
  have hr_bal : rS M s_bal = 1 := by
    unfold rS
    have h0 : ∑ k : Fin M, termRSub k s_bal = 0 :=
      Finset.sum_eq_zero fun k _ => termRSub_zero k s_bal (hbal_218 k)
    rw [h0, sub_zero]
  have hx_pl : profX M u_pl = 0 := by
    change xS M s_pl = 0
    rw [xS_eq_termX j s_pl (by linarith) (by linarith)]
    unfold termX
    rw [hpl,
        bump_eq_zero_of_ge (by norm_num) (by norm_num : (46/5 : ℝ) ≤ 10),
        bump_eq_zero_of_le (by norm_num) (by norm_num : (10 : ℝ) ≤ 54/5),
        bump_eq_zero_of_ge (by norm_num) (by norm_num : (71/10 : ℝ) ≤ 10),
        bump_eq_zero_of_le (by norm_num) (by norm_num : (10 : ℝ) ≤ 129/10)]
    ring
  have hr_pl : rS M s_pl = 1 / 10 := by
    rw [rS_eq_single j s_pl (by linarith) (by linarith)]
    unfold termRSub
    rw [hpl, bump_eq_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hv_le : (((c j).1.val : ℕ) : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast (Nat.le_of_lt_succ (c j).1.isLt)
  have hj_le : (j.val : ℝ) + 1 ≤ (M : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt j.isLt)
  have hρ_bal : profR M u_bal * Real.sqrt (1 - u_bal ^ 2) = 1 := by
    rw [rho_eq_rS_of_mid M hM (by linarith) (by unfold Smax; linarith), hr_bal]
  have hs_pl_val : s_pl = 20 * (j.val : ℝ) + 12 := by unfold tj at hpl; linarith
  have hρ_pl : profR M u_pl * Real.sqrt (1 - u_pl ^ 2) = 1 / 10 := by
    rw [rho_eq_rS_of_mid M hM (by linarith) (by unfold Smax; linarith), hr_pl]
  exact ⟨hx_bal, hx_pl, hρ_bal, hρ_pl⟩

private lemma outer_x_bounds {M : ℕ} (j : Fin M) {s : ℝ}
    (h416 : 4 < tj j s ∧ tj j s < 16) (hnot : ¬ (17 / 2 ≤ tj j s ∧ tj j s ≤ 23 / 2)) :
    8 * ((j.val : ℝ) + 1) ≤ xS M s ∧ xS M s ≤ 8 * ((j.val : ℝ) + 1) + 2 := by
  rw [xS_eq_termX j s (by linarith) (by linarith)]
  unfold termX
  set t := tj j s
  have hb3_0 := bump_nonneg (18/5) (39/10) (33/5) (71/10) t
  have hb3_1 := bump_le_one (18/5) (39/10) (33/5) (71/10) t
  have hb4_0 := bump_nonneg (129/10) (67/5) (161/10) (82/5) t
  have hb4_1 := bump_le_one (129/10) (67/5) (161/10) (82/5) t
  by_cases hleft : t < 17 / 2
  · rw [bump_eq_one (by norm_num) (by norm_num) (by linarith) (le_of_lt hleft),
        bump_eq_zero_of_le (by norm_num) (by linarith : t ≤ 54 / 5),
        bump_eq_zero_of_le (by norm_num) (by linarith : t ≤ 129 / 10)]
    constructor <;> linarith
  · have hright : 23 / 2 < t := lt_of_not_ge fun h2 => hnot ⟨le_of_not_gt hleft, h2⟩
    rw [bump_eq_zero_of_ge (by norm_num) (by linarith : (46 / 5 : ℝ) ≤ t),
        bump_eq_one (by norm_num) (by norm_num) (le_of_lt hright) (by linarith),
        bump_eq_zero_of_ge (by norm_num) (by linarith : (71 / 10 : ℝ) ≤ t)]
    constructor <;> linarith

private lemma no_outer_mid_clash {M : ℕ} (c : Fin M → Fin (M + 1) × Bool)
    (j₁ j₂ : Fin M) {s₁ s₂ : ℝ}
    (h1_416 : 4 < tj j₁ s₁ ∧ tj j₁ s₁ < 16)
    (h1_out : ¬ (17 / 2 ≤ tj j₁ s₁ ∧ tj j₁ s₁ ≤ 23 / 2))
    (h2_mid : 17 / 2 ≤ tj j₂ s₂ ∧ tj j₂ s₂ ≤ 23 / 2)
    (hz : zS c s₁ = zS c s₂) (hw : wS c s₁ = wS c s₂) : False := by
  have hz2 : zS c s₂ = zp c j₂ := by
    rw [zS_eq_single c j₂ s₂ (by linarith) (by linarith)]
    unfold termZ
    rw [bump_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith)]
    ring
  have hw2_abs : |wS c s₂| ≤ 15 := by
    rw [wS_eq_termW c j₂ s₂ (by linarith) (by linarith)]
    unfold termW
    rw [bump_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith), mul_one,
        abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_sw, mul_one]
    have : |tj j₂ s₂ - 10| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  by_cases h1_zlin : tj j₁ s₁ ≤ 73 / 10 ∨ 127 / 10 ≤ tj j₁ s₁
  · have hz1 : zS c s₁ = hSlope M * s₁ := by
      rw [zS_eq_single c j₁ s₁ (by linarith) (by linarith), termZ_zero c j₁ s₁ h1_zlin, add_zero]
    have hs1_lo : 20 * (j₁.val : ℝ) + 6 < s₁ := by unfold tj at h1_416; linarith
    have hs1_hi : s₁ < 20 * (j₁.val : ℝ) + 18 := by unfold tj at h1_416; linarith
    have hH_pos : 0 < hSlope M := by unfold hSlope; positivity
    have hj2_pos : 0 < 4 * ((j₂.val : ℝ) + 1) := by positivity
    have hj2_lt : 4 * ((j₂.val : ℝ) + 1) < hSlope M := by
      unfold hSlope
      have : (j₂.val : ℝ) < (M : ℝ) := by exact_mod_cast j₂.isLt
      linarith
    have heq : hSlope M * s₁ = zp c j₂ := by linarith
    unfold zp at heq
    rcases lt_trichotomy j₁.val (c j₂).1.val with hlt | hveq | hgt
    · have : ((j₁.val : ℝ) + 1) ≤ (((c j₂).1.val : ℕ) : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hlt)
      nlinarith
    · have : (j₁.val : ℝ) = (((c j₂).1.val : ℕ) : ℝ) := by exact_mod_cast hveq
      nlinarith
    · have : ((((c j₂).1.val : ℕ) : ℝ) + 1) ≤ (j₁.val : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hgt)
      nlinarith
  · have h1_in : 73 / 10 < tj j₁ s₁ ∧ tj j₁ s₁ < 127 / 10 :=
      ⟨lt_of_not_ge fun h => h1_zlin (Or.inl h), lt_of_not_ge fun h => h1_zlin (Or.inr h)⟩
    have hw1_abs : 15 < |wS c s₁| := by
      rw [wS_eq_termW c j₁ s₁ (by linarith) (by linarith)]
      unfold termW
      rw [bump_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith), mul_one,
          abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_sw, mul_one]
      have hgt : 3 / 2 < |tj j₁ s₁ - 10| := by
        by_cases hlt : tj j₁ s₁ < 17 / 2
        · rw [abs_of_neg (by linarith)]; linarith
        · have : 23 / 2 < tj j₁ s₁ := lt_of_not_ge fun h2 => h1_out ⟨le_of_not_gt hlt, h2⟩
          rw [abs_of_pos (by linarith)]; linarith
      linarith
    rw [hw] at hw1_abs
    linarith

private lemma prof_circle_sep (M : ℕ) (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool)
    (u₁ : ℝ) (hu₁ : u₁ ∈ Set.Icc (-1 : ℝ) 1)
    (u₂ : ℝ) (hu₂ : u₂ ∈ Set.Icc (-1 : ℝ) 1)
    (hlt : u₁ < u₂) (hz : profZ c u₁ = profZ c u₂) (hw : profW c u₁ = profW c u₂) :
    let ρ₁ := profR M u₁ * Real.sqrt (1 - u₁ ^ 2)
    let ρ₂ := profR M u₂ * Real.sqrt (1 - u₂ ^ 2)
    (ρ₁ + ρ₂) ^ 2 < (profX M u₁ - profX M u₂) ^ 2 + (profY M u₁ - profY M u₂) ^ 2 ∨
    (profX M u₁ - profX M u₂) ^ 2 + (profY M u₁ - profY M u₂) ^ 2 < (ρ₁ - ρ₂) ^ 2 := by
  dsimp only
  let s₁ := sOfU M u₁
  let s₂ := sOfU M u₂
  have hS : (86 : ℝ) ≤ Smax M := by
    unfold Smax
    have : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hs_lt : s₁ < s₂ := by
    dsimp only [s₁, s₂]; unfold sOfU; nlinarith
  have hy0 : (profY M u₁ - profY M u₂) ^ 2 = 0 := by unfold profY; norm_num
  by_cases hw0 : wS c s₁ = 0
  · have hw2 : wS c s₂ = 0 := by
      change profW c u₂ = 0; rw [← hw]; exact hw0
    rcases wS_eq_zero_cases c hw0 with h1_out | ⟨j₁, hj₁⟩ <;>
      rcases wS_eq_zero_cases c hw2 with h2_out | ⟨j₂, hj₂⟩
    · exfalso
      have hz1 : zS c s₁ = hSlope M * s₁ := by
        unfold zS
        rw [Finset.sum_eq_zero fun k _ => termZ_zero c k s₁
          ((h1_out k).imp (fun h => by linarith) (fun h => by linarith)), add_zero]
      have hz2 : zS c s₂ = hSlope M * s₂ := by
        unfold zS
        rw [Finset.sum_eq_zero fun k _ => termZ_zero c k s₂
          ((h2_out k).imp (fun h => by linarith) (fun h => by linarith)), add_zero]
      have hH : 0 < hSlope M := by unfold hSlope; positivity
      have heq : zS c s₁ = zS c s₂ := hz
      nlinarith only [hz1, hz2, hH, heq, hs_lt]
    · right
      obtain ⟨hx1, hx2, hρ1, hρ2⟩ := ribbon_nested_eval hM c j₂ h1_out hj₂ hz
      rw [hy0, hx1, hx2, hρ1, hρ2]; norm_num
    · right
      obtain ⟨hx2, hx1, hρ2, hρ1⟩ := ribbon_nested_eval hM c j₁ h2_out hj₁ hz.symm
      rw [hy0, hx1, hx2, hρ1, hρ2]; norm_num
    · exfalso
      have hz1 : zS c s₁ = zp c j₁ := by
        rw [zS_eq_single c j₁ s₁ (by linarith) (by linarith)]
        unfold termZ
        rw [hj₁, bump_eq_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; ring
      have hz2 : zS c s₂ = zp c j₂ := by
        rw [zS_eq_single c j₂ s₂ (by linarith) (by linarith)]
        unfold termZ
        rw [hj₂, bump_eq_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; ring
      have hz' : zS c s₁ = zS c s₂ := hz
      have hj_eq : j₁ = j₂ := zp_injective c (by linarith only [hz', hz1, hz2])
      subst hj_eq
      unfold tj at hj₁ hj₂
      linarith
  · left
    have hw2 : wS c s₂ ≠ 0 := by
      change profW c u₂ ≠ 0; rw [← hw]; exact hw0
    obtain ⟨j₁, h1_lo, h1_hi, h1_ne⟩ := wS_ne_zero_window c hw0
    obtain ⟨j₂, h2_lo, h2_hi, h2_ne⟩ := wS_ne_zero_window c hw2
    have hρ1_nn : 0 ≤ profR M u₁ * Real.sqrt (1 - u₁ ^ 2) :=
      mul_nonneg (le_of_lt (profR_pos M hM u₁ hu₁)) (Real.sqrt_nonneg _)
    have hρ2_nn : 0 ≤ profR M u₂ * Real.sqrt (1 - u₂ ^ 2) :=
      mul_nonneg (le_of_lt (profR_pos M hM u₂ hu₂)) (Real.sqrt_nonneg _)
    have hr1 : rS M s₁ = 1 / 10 := by
      rw [rS_eq_single j₁ s₁ (by linarith) (by linarith)]
      unfold termRSub
      rw [bump_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith)]; norm_num
    have hr2 : rS M s₂ = 1 / 10 := by
      rw [rS_eq_single j₂ s₂ (by linarith) (by linarith)]
      unfold termRSub
      rw [bump_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith)]; norm_num
    have hρ1_le : profR M u₁ * Real.sqrt (1 - u₁ ^ 2) ≤ 1 / 10 := by
      calc profR M u₁ * Real.sqrt (1 - u₁ ^ 2) ≤ rS M s₁ := rho_le_rS M hu₁
        _ = 1 / 10 := hr1
    have hρ2_le : profR M u₂ * Real.sqrt (1 - u₂ ^ 2) ≤ 1 / 10 := by
      calc profR M u₂ * Real.sqrt (1 - u₂ ^ 2) ≤ rS M s₂ := rho_le_rS M hu₂
        _ = 1 / 10 := hr2
    suffices hgap : 1 ≤ (profX M u₁ - profX M u₂) ^ 2 by
      rw [hy0, add_zero]; nlinarith only [hρ1_nn, hρ2_nn, hρ1_le, hρ2_le, hgap]
    by_cases hjeq : j₁ = j₂
    · subst hjeq
      have ht_lt : tj j₁ s₁ < tj j₁ s₂ := by unfold tj; linarith
      have hw_rel : (tj j₁ s₁ - 10) * bump 4 (13/2) (27/2) 16 (tj j₁ s₁) =
          (tj j₁ s₂ - 10) * bump 4 (13/2) (27/2) 16 (tj j₁ s₂) := by
        have hweq : wS c s₁ = wS c s₂ := hw
        rw [wS_eq_termW c j₁ s₁ (by linarith) (by linarith),
            wS_eq_termW c j₁ s₂ (by linarith) (by linarith)] at hweq
        unfold termW at hweq
        have hsw : 10 * sw c j₁ ≠ 0 := mul_ne_zero (by norm_num) (sw_ne_zero c j₁)
        have hweq' : (10 * sw c j₁) * ((tj j₁ s₁ - 10) * bump 4 (13/2) (27/2) 16 (tj j₁ s₁)) =
            (10 * sw c j₁) * ((tj j₁ s₂ - 10) * bump 4 (13/2) (27/2) 16 (tj j₁ s₂)) := by
          linarith
        exact mul_left_cancel₀ hsw hweq'
      have hb1_pos : 0 < bump 4 (13/2) (27/2) 16 (tj j₁ s₁) :=
        bump_pos (by norm_num) (by norm_num) h1_lo h1_hi
      have hb2_pos : 0 < bump 4 (13/2) (27/2) 16 (tj j₁ s₂) :=
        bump_pos (by norm_num) (by norm_num) h2_lo h2_hi
      rcases lt_or_gt_of_ne h1_ne with ht1_lt10 | ht1_gt10
      · have ht2_lt10 : tj j₁ s₂ < 10 := by
          rcases lt_or_gt_of_ne h2_ne with h | h
          · exact h
          · exfalso; nlinarith only [ht1_lt10, h, hb1_pos, hb2_pos, hw_rel]
        have ht1_lt65 : tj j₁ s₁ < 13 / 2 := by
          by_contra hge
          have hge' : 13 / 2 ≤ tj j₁ s₁ := le_of_not_gt hge
          rw [bump_eq_one (by norm_num) (by norm_num) hge' (by linarith only [ht1_lt10]),
              bump_eq_one (by norm_num) (by norm_num) (by linarith only [hge', ht_lt])
                (by linarith only [ht2_lt10])] at hw_rel
          linarith only [ht_lt, hw_rel]
        have ht2_gt73 : 73 / 10 < tj j₁ s₂ := by
          by_contra hle
          have hle' : tj j₁ s₂ ≤ 73 / 10 := le_of_not_gt hle
          have hz1 : zS c s₁ = hSlope M * s₁ := by
            rw [zS_eq_single c j₁ s₁ (by linarith only [h1_lo]) (by linarith only [h1_hi]),
                termZ_zero c j₁ s₁ (Or.inl (by linarith only [ht1_lt65])), add_zero]
          have hz2 : zS c s₂ = hSlope M * s₂ := by
            rw [zS_eq_single c j₁ s₂ (by linarith only [h2_lo]) (by linarith only [h2_hi]),
                termZ_zero c j₁ s₂ (Or.inl hle'), add_zero]
          have hH : 0 < hSlope M := by unfold hSlope; positivity
          have heq : zS c s₁ = zS c s₂ := hz
          nlinarith only [hz1, hz2, hH, heq, hs_lt]
        have hx1 : profX M u₁ = 8 * ((j₁.val : ℝ) + 1) + 2 := by
          change xS M s₁ = _
          rw [xS_eq_termX j₁ s₁ (by linarith) (by linarith)]
          unfold termX
          rw [bump_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith),
              bump_eq_zero_of_le (by norm_num) (by linarith),
              bump_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith),
              bump_eq_zero_of_le (by norm_num) (by linarith)]
          ring
        have hx2 : profX M u₂ ≤ 8 * ((j₁.val : ℝ) + 1) := by
          change xS M s₂ ≤ _
          rw [xS_eq_termX j₁ s₂ (by linarith) (by linarith)]
          unfold termX
          rw [bump_eq_zero_of_le (by norm_num) (by linarith : tj j₁ s₂ ≤ 54 / 5),
              bump_eq_zero_of_ge (by norm_num) (by linarith : (71 / 10 : ℝ) ≤ tj j₁ s₂),
              bump_eq_zero_of_le (by norm_num) (by linarith : tj j₁ s₂ ≤ 129 / 10)]
          have hb_le := bump_le_one 2 (7/2) (17/2) (46/5) (tj j₁ s₂)
          have hpos : 0 < 8 * ((j₁.val : ℝ) + 1) := by positivity
          nlinarith only [hb_le, hpos]
        have hdiff : 2 ≤ profX M u₁ - profX M u₂ := by linarith only [hx1, hx2]
        nlinarith only [hdiff]
      · have ht2_gt10 : 10 < tj j₁ s₂ := by linarith only [ht1_gt10, ht_lt]
        have ht2_gt135 : 27 / 2 < tj j₁ s₂ := by
          by_contra hle
          have hle' : tj j₁ s₂ ≤ 27 / 2 := le_of_not_gt hle
          rw [bump_eq_one (by norm_num) (by norm_num) (by linarith only [ht1_gt10])
                (by linarith only [ht_lt, hle']),
              bump_eq_one (by norm_num) (by norm_num) (by linarith only [ht2_gt10]) hle'] at hw_rel
          linarith only [ht_lt, hw_rel]
        have ht1_lt127 : tj j₁ s₁ < 127 / 10 := by
          by_contra hge
          have hge' : 127 / 10 ≤ tj j₁ s₁ := le_of_not_gt hge
          have hz1 : zS c s₁ = hSlope M * s₁ := by
            rw [zS_eq_single c j₁ s₁ (by linarith only [h1_lo]) (by linarith only [h1_hi]),
                termZ_zero c j₁ s₁ (Or.inr hge'), add_zero]
          have hz2 : zS c s₂ = hSlope M * s₂ := by
            rw [zS_eq_single c j₁ s₂ (by linarith only [h2_lo]) (by linarith only [h2_hi]),
                termZ_zero c j₁ s₂ (Or.inr (by linarith only [ht2_gt135])), add_zero]
          have hH : 0 < hSlope M := by unfold hSlope; positivity
          have heq : zS c s₁ = zS c s₂ := hz
          nlinarith only [hz1, hz2, hH, heq, hs_lt]
        have hx2 : profX M u₂ = 8 * ((j₁.val : ℝ) + 1) + 2 := by
          change xS M s₂ = _
          rw [xS_eq_termX j₁ s₂ (by linarith only [h2_lo]) (by linarith only [h2_hi])]
          unfold termX
          rw [bump_eq_zero_of_ge (by norm_num) (by linarith only [ht2_gt135]),
              bump_eq_one (by norm_num) (by norm_num) (by linarith only [ht2_gt135])
                (by linarith only [h2_hi]),
              bump_eq_zero_of_ge (by norm_num) (by linarith only [ht2_gt135]),
              bump_eq_one (by norm_num) (by norm_num) (by linarith only [ht2_gt135])
                (by linarith only [h2_hi])]
          ring
        have hx1 : profX M u₁ ≤ 8 * ((j₁.val : ℝ) + 1) := by
          change xS M s₁ ≤ _
          rw [xS_eq_termX j₁ s₁ (by linarith only [h1_lo]) (by linarith only [h1_hi])]
          unfold termX
          rw [bump_eq_zero_of_ge (by norm_num) (by linarith only [ht1_gt10] : (46 / 5 : ℝ) ≤ tj j₁ s₁),
              bump_eq_zero_of_ge (by norm_num) (by linarith only [ht1_gt10] : (71 / 10 : ℝ) ≤ tj j₁ s₁),
              bump_eq_zero_of_le (by norm_num) (by linarith only [ht1_lt127] : tj j₁ s₁ ≤ 129 / 10)]
          have hb_le := bump_le_one (54/5) (23/2) (33/2) 18 (tj j₁ s₁)
          have hpos : 0 < 8 * ((j₁.val : ℝ) + 1) := by positivity
          nlinarith only [hb_le, hpos]
        have hdiff : 2 ≤ profX M u₂ - profX M u₁ := by linarith only [hx1, hx2]
        nlinarith only [hdiff]
    · by_cases hm1 : 17 / 2 ≤ tj j₁ s₁ ∧ tj j₁ s₁ ≤ 23 / 2 <;>
        by_cases hm2 : 17 / 2 ≤ tj j₂ s₂ ∧ tj j₂ s₂ ≤ 23 / 2
      · exfalso
        have hz1 : zS c s₁ = zp c j₁ := by
          rw [zS_eq_single c j₁ s₁ (by linarith) (by linarith)]
          unfold termZ
          rw [bump_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith)]; ring
        have hz2 : zS c s₂ = zp c j₂ := by
          rw [zS_eq_single c j₂ s₂ (by linarith) (by linarith)]
          unfold termZ
          rw [bump_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith)]; ring
        have hz' : zS c s₁ = zS c s₂ := hz
        exact hjeq (zp_injective c (by linarith only [hz', hz1, hz2]))
      · exact (no_outer_mid_clash c j₂ j₁ ⟨h2_lo, h2_hi⟩ hm2 hm1 hz.symm hw.symm).elim
      · exact (no_outer_mid_clash c j₁ j₂ ⟨h1_lo, h1_hi⟩ hm1 hm2 hz hw).elim
      · have hx1 := outer_x_bounds j₁ ⟨h1_lo, h1_hi⟩ hm1
        have hx2 := outer_x_bounds j₂ ⟨h2_lo, h2_hi⟩ hm2
        change 1 ≤ (xS M s₁ - xS M s₂) ^ 2
        rcases lt_or_gt_of_ne (fun h : j₁.val = j₂.val => hjeq (Fin.ext h)) with hlt' | hgt'
        · have hle_j : ((j₁.val : ℝ) + 1) ≤ (j₂.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt')
          have hdiff : 6 ≤ xS M s₂ - xS M s₁ := by linarith only [hx1.1, hx1.2, hx2.1, hx2.2, hle_j]
          nlinarith only [hdiff]
        · have hle_j : ((j₂.val : ℝ) + 1) ≤ (j₁.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt')
          have hdiff : 6 ≤ xS M s₁ - xS M s₂ := by linarith only [hx1.1, hx1.2, hx2.1, hx2.2, hle_j]
          nlinarith only [hdiff]

private theorem ribbon_profile_isValid :
    R2Sub.H3 := by
  intro M c hM _
  obtain ⟨hcdX, hcdY, hcdZ, hcdW, hcdR⟩ := prof_contDiff M hM c
  exact ⟨hcdX, hcdY, hcdZ, hcdW, hcdR, profR_pos M hM, deriv_profZ_or_profW M hM c,
    prof_circle_sep M hM c⟩

end

end R2SubH3

theorem OMA_sol_3 :
    R2Sub.H3 :=
  R2SubH3.ribbon_profile_isValid


-- Credit: @bigdegenenergy

namespace ModACocycle

open scoped Manifold ContDiff

noncomputable section

open OMA.S_opg_unsolvability_of_word_problem_for_2_knot_complements

def cylAmbient (x y z w R : ℝ → ℝ) (u : E3) : E4 :=
  WithLp.toLp 2 ![x (u 2) + R (u 2) * u 0, y (u 2) + R (u 2) * u 1, z (u 2), w (u 2)]

def cylEmbed (x y z w R : ℝ → ℝ) (q : S2) : E4 :=
  cylAmbient x y z w R q.val

def bump (a b c d t : ℝ) : ℝ :=
  Real.smoothTransition ((t - a) / (b - a)) * Real.smoothTransition ((d - t) / (d - c))

def Smax (M : ℕ) : ℝ := 20 * (M : ℝ) + 6
def hSlope (M : ℕ) : ℝ := 4 * ((M : ℝ) + 2)
def sOfU (M : ℕ) (u : ℝ) : ℝ := (Smax M / 2) * (u + 1)
def uOfS (M : ℕ) (s : ℝ) : ℝ := 2 * s / Smax M - 1
def tj {M : ℕ} (j : Fin M) (s : ℝ) : ℝ := s - (20 * (j.val : ℝ) + 2)

def zp {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (j : Fin M) : ℝ :=
  hSlope M * (20 * (((c j).1.val : ℕ) : ℝ) + 2) + 4 * ((j.val : ℝ) + 1)

def sw {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (j : Fin M) : ℝ :=
  if (c j).2 then 1 else -1

def termX {M : ℕ} (j : Fin M) (s : ℝ) : ℝ :=
  8 * ((j.val : ℝ) + 1) *
      (bump 2 (7/2) (17/2) (46/5) (tj j s) + bump (54/5) (23/2) (33/2) 18 (tj j s)) +
    2 * bump (18/5) (39/10) (33/5) (71/10) (tj j s) +
    2 * bump (129/10) (67/5) (161/10) (82/5) (tj j s)

def termZ {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (j : Fin M) (s : ℝ) : ℝ :=
  (zp c j - hSlope M * s) * bump (73/10) (41/5) (59/5) (127/10) (tj j s)

def termW {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (j : Fin M) (s : ℝ) : ℝ :=
  (10 * sw c j) * (tj j s - 10) * bump 4 (13/2) (27/2) 16 (tj j s)

def termRSub {M : ℕ} (j : Fin M) (s : ℝ) : ℝ :=
  (9 / 10 : ℝ) * bump 2 (7/2) (33/2) 18 (tj j s)

def xS (M : ℕ) (s : ℝ) : ℝ := ∑ j : Fin M, termX j s
def zS {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (s : ℝ) : ℝ :=
  hSlope M * s + ∑ j : Fin M, termZ c j s
def wS {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (s : ℝ) : ℝ := ∑ j : Fin M, termW c j s
def rS (M : ℕ) (s : ℝ) : ℝ := 1 - ∑ j : Fin M, termRSub j s

def scaleU (M : ℕ) (u : ℝ) : ℝ :=
  1 + (1 / Real.sqrt (1 - u ^ 2) - 1) *
    bump (1/2) (3/2) (Smax M - 3/2) (Smax M - 1/2) (sOfU M u)

def profX (M : ℕ) (u : ℝ) : ℝ := xS M (sOfU M u)
def profY (_ : ℕ) (_ : ℝ) : ℝ := 0
def profZ {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (u : ℝ) : ℝ := zS c (sOfU M u)
def profW {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (u : ℝ) : ℝ := wS c (sOfU M u)
def profR (M : ℕ) (u : ℝ) : ℝ := rS M (sOfU M u) * scaleU M u
def cylRho (M : ℕ) (u : ℝ) : ℝ := profR M u * Real.sqrt (1 - u ^ 2)

def ribbonAmbient {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) : E3 → E4 :=
  cylAmbient (profX M) (profY M) (profZ c) (profW c) (profR M)

def ribbonEmbed {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) : S2 → E4 :=
  cylEmbed (profX M) (profY M) (profZ c) (profW c) (profR M)

abbrev Comp {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) := ↥(Set.range (ribbonEmbed c))ᶜ

def LinRels {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) : Set (FreeGroup (Fin (M + 1))) :=
  Set.range fun j : Fin M =>
    FreeGroup.of j.castSucc * FreeGroup.mk [c j] * (FreeGroup.mk [c j] * FreeGroup.of j.succ)⁻¹

-- Basic bump and profile lemmas
lemma bump_contDiff (a b c d : ℝ) : ContDiff ℝ ∞ (bump a b c d) := by
  unfold bump
  exact (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (b - a))).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const (d - c)))

lemma bump_nonneg (a b c d t : ℝ) : 0 ≤ bump a b c d t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma bump_le_one (a b c d t : ℝ) : bump a b c d t ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

lemma bump_eq_zero_of_le {a b c d t : ℝ} (hab : a < b) (ht : t ≤ a) : bump a b c d t = 0 := by
  unfold bump
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_mul]

lemma bump_eq_zero_of_ge {a b c d t : ℝ} (hcd : c < d) (ht : d ≤ t) : bump a b c d t = 0 := by
  unfold bump
  have h2 : (d - t) / (d - c) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [Real.smoothTransition.zero_of_nonpos h2, mul_zero]

lemma bump_eq_one {a b c d t : ℝ} (hab : a < b) (hcd : c < d) (hbt : b ≤ t) (htc : t ≤ c) :
    bump a b c d t = 1 := by
  unfold bump
  rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith)),
      Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith)), mul_one]

lemma bump_pos {a b c d t : ℝ} (hab : a < b) (hcd : c < d) (hat : a < t) (htd : t < d) :
    0 < bump a b c d t := by
  unfold bump
  exact mul_pos (Real.smoothTransition.pos_of_pos (div_pos (by linarith) (by linarith)))
    (Real.smoothTransition.pos_of_pos (div_pos (by linarith) (by linarith)))

lemma sw_ne_zero {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (j : Fin M) : sw c j ≠ 0 := by
  unfold sw; split_ifs <;> norm_num

lemma sw_sq {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (j : Fin M) : sw c j * sw c j = 1 := by
  unfold sw; split_ifs <;> norm_num

lemma abs_sw {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (j : Fin M) : |sw c j| = 1 := by
  unfold sw; split_ifs <;> norm_num

lemma sOfU_uOfS {M : ℕ} (s : ℝ) : sOfU M (uOfS M s) = s := by
  have hS : Smax M ≠ 0 := by unfold Smax; positivity
  unfold sOfU uOfS; field_simp [hS]; ring

lemma uOfS_sOfU {M : ℕ} (u : ℝ) : uOfS M (sOfU M u) = u := by
  have hS : Smax M ≠ 0 := by unfold Smax; positivity
  unfold sOfU uOfS; field_simp [hS]; ring

lemma sum_eq_single_of_window {M : ℕ} {s : ℝ} (f : Fin M → ℝ)
    (hzero : ∀ k : Fin M, tj k s ≤ 2 ∨ 18 ≤ tj k s → f k = 0)
    (j : Fin M) (hlo : 0 ≤ tj j s) (hhi : tj j s ≤ 20) :
    ∑ k : Fin M, f k = f j := by
  apply Finset.sum_eq_single j
  · intro k _ hkj
    apply hzero k
    have hne : k.val ≠ j.val := fun h => hkj (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · right
      have : ((k.val : ℝ) + 1) ≤ (j.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
      unfold tj at hlo ⊢; linarith
    · left
      have : ((j.val : ℝ) + 1) ≤ (k.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt)
      unfold tj at hhi ⊢; linarith
  · intro hj; exact (hj (Finset.mem_univ j)).elim

lemma exists_window_or_outside {M : ℕ} (s : ℝ) :
    (∀ k : Fin M, tj k s ≤ 2 ∨ 18 ≤ tj k s) ∨ (∃ j : Fin M, 2 < tj j s ∧ tj j s < 18) := by
  by_cases h : ∃ j : Fin M, 2 < tj j s ∧ tj j s < 18
  · exact Or.inr h
  · left; intro k; by_contra hnk
    exact h ⟨k, lt_of_not_ge fun h1 => hnk (Or.inl h1), lt_of_not_ge fun h2 => hnk (Or.inr h2)⟩

lemma termX_zero {M : ℕ} (k : Fin M) (s : ℝ) (h : tj k s ≤ 2 ∨ 18 ≤ tj k s) : termX k s = 0 := by
  unfold termX
  rcases h with hle | hge
  · rw [bump_eq_zero_of_le (by norm_num) hle, bump_eq_zero_of_le (by norm_num) (by linarith),
        bump_eq_zero_of_le (by norm_num) (by linarith), bump_eq_zero_of_le (by norm_num) (by linarith)]; ring
  · rw [bump_eq_zero_of_ge (by norm_num) (by linarith), bump_eq_zero_of_ge (by norm_num) hge,
        bump_eq_zero_of_ge (by norm_num) (by linarith), bump_eq_zero_of_ge (by norm_num) (by linarith)]; ring

lemma termZ_zero {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (k : Fin M) (s : ℝ)
    (h : tj k s ≤ 73/10 ∨ 127/10 ≤ tj k s) : termZ c k s = 0 := by
  unfold termZ
  rcases h with hle | hge
  · rw [bump_eq_zero_of_le (by norm_num) hle, mul_zero]
  · rw [bump_eq_zero_of_ge (by norm_num) hge, mul_zero]

lemma termW_zero {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (k : Fin M) (s : ℝ)
    (h : tj k s ≤ 4 ∨ 16 ≤ tj k s) : termW c k s = 0 := by
  unfold termW
  rcases h with hle | hge
  · rw [bump_eq_zero_of_le (by norm_num) hle, mul_zero]
  · rw [bump_eq_zero_of_ge (by norm_num) hge, mul_zero]

lemma termRSub_zero {M : ℕ} (k : Fin M) (s : ℝ) (h : tj k s ≤ 2 ∨ 18 ≤ tj k s) : termRSub k s = 0 := by
  unfold termRSub
  rcases h with hle | hge
  · rw [bump_eq_zero_of_le (by norm_num) hle, mul_zero]
  · rw [bump_eq_zero_of_ge (by norm_num) hge, mul_zero]

lemma xS_eq_termX {M : ℕ} (j : Fin M) (s : ℝ) (h0 : 0 ≤ tj j s) (h20 : tj j s ≤ 20) :
    xS M s = termX j s :=
  sum_eq_single_of_window (fun k => termX k s) (fun k hk => termX_zero k s hk) j h0 h20

lemma zS_eq_single {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (j : Fin M) (s : ℝ)
    (h0 : 0 ≤ tj j s) (h20 : tj j s ≤ 20) :
    zS c s = hSlope M * s + termZ c j s := by
  unfold zS; congr 1
  exact sum_eq_single_of_window (fun k => termZ c k s)
    (fun k hk => termZ_zero c k s (hk.imp (fun h => by linarith) (fun h => by linarith))) j h0 h20

lemma wS_eq_termW {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (j : Fin M) (s : ℝ)
    (h0 : 0 ≤ tj j s) (h20 : tj j s ≤ 20) :
    wS c s = termW c j s :=
  sum_eq_single_of_window (fun k => termW c k s)
    (fun k hk => termW_zero c k s (hk.imp (fun h => by linarith) (fun h => by linarith))) j h0 h20

lemma rS_eq_single {M : ℕ} (j : Fin M) (s : ℝ) (h0 : 0 ≤ tj j s) (h20 : tj j s ≤ 20) :
    rS M s = 1 - termRSub j s := by
  unfold rS; congr 1
  exact sum_eq_single_of_window (fun k => termRSub k s) (fun k hk => termRSub_zero k s hk) j h0 h20

lemma rS_bounds (M : ℕ) (s : ℝ) : 1 / 10 ≤ rS M s ∧ rS M s ≤ 1 := by
  rcases exists_window_or_outside (M := M) s with hout | ⟨j, hj1, hj2⟩
  · unfold rS
    rw [Finset.sum_eq_zero fun k _ => termRSub_zero k s (hout k)]
    constructor <;> norm_num
  · rw [rS_eq_single j s (by linarith) (by linarith)]
    unfold termRSub
    have hb0 := bump_nonneg 2 (7/2) (33/2) 18 (tj j s)
    have hb1 := bump_le_one 2 (7/2) (33/2) 18 (tj j s)
    constructor <;> linarith

lemma scaleU_ge_one (M : ℕ) (hM : 4 ≤ M) {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    1 ≤ scaleU M u := by
  have hS : (86 : ℝ) ≤ Smax M := by
    unfold Smax
    have hm : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  unfold scaleU
  set b := bump (1/2) (3/2) (Smax M - 3/2) (Smax M - 1/2) (sOfU M u)
  by_cases hend : u = -1 ∨ u = 1
  · rcases hend with rfl | rfl
    · have hs0 : sOfU M (-1) = 0 := by unfold sOfU; ring
      have hb0 : b = 0 := by dsimp only [b]; rw [hs0]; exact bump_eq_zero_of_le (by norm_num) (by norm_num)
      rw [hb0, mul_zero, add_zero]
    · have hs1 : sOfU M 1 = Smax M := by unfold sOfU; ring
      have hb0 : b = 0 := by dsimp only [b]; rw [hs1]; exact bump_eq_zero_of_ge (by linarith) (by linarith)
      rw [hb0, mul_zero, add_zero]
  · have hlt1 : -1 < u := lt_of_le_of_ne hu.1 (fun h => hend (Or.inl h.symm))
    have hlt2 : u < 1 := lt_of_le_of_ne hu.2 (fun h => hend (Or.inr h))
    have hsq_pos : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
    have hsq_le : Real.sqrt (1 - u ^ 2) ≤ 1 := by
      calc Real.sqrt (1 - u ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u])
        _ = 1 := Real.sqrt_one
    have hinv : 1 ≤ 1 / Real.sqrt (1 - u ^ 2) := (one_le_div hsq_pos).mpr hsq_le
    nlinarith [bump_nonneg (1/2) (3/2) (Smax M - 3/2) (Smax M - 1/2) (sOfU M u)]

lemma profR_pos (M : ℕ) (hM : 4 ≤ M) (u : ℝ) (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    0 < profR M u := by
  unfold profR; nlinarith [(rS_bounds M (sOfU M u)).1, scaleU_ge_one M hM hu]

lemma rho_le_rS (M : ℕ) {u : ℝ} (_hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    cylRho M u ≤ rS M (sOfU M u) := by
  unfold cylRho profR scaleU
  set b := bump (1/2) (3/2) (Smax M - 3/2) (Smax M - 1/2) (sOfU M u)
  set sq := Real.sqrt (1 - u ^ 2)
  have hr_nn : 0 ≤ rS M (sOfU M u) := by linarith [(rS_bounds M (sOfU M u)).1]
  by_cases hsq0 : sq = 0
  · rw [hsq0, mul_zero]; exact hr_nn
  · have hsq_le : sq ≤ 1 := by
      calc Real.sqrt (1 - u ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u])
        _ = 1 := Real.sqrt_one
    have hb_le : b ≤ 1 := bump_le_one _ _ _ _ _
    have hcalc : (1 + (1 / sq - 1) * b) * sq = sq + (1 - sq) * b := by field_simp [hsq0]
    have hle1 : (1 + (1 / sq - 1) * b) * sq ≤ 1 := by rw [hcalc]; nlinarith
    calc rS M (sOfU M u) * (1 + (1 / sq - 1) * b) * sq
        = rS M (sOfU M u) * ((1 + (1 / sq - 1) * b) * sq) := by ring
      _ ≤ rS M (sOfU M u) * 1 := mul_le_mul_of_nonneg_left hle1 hr_nn
      _ = rS M (sOfU M u) := mul_one _

lemma rho_eq_rS_of_mid (M : ℕ) (hM : 4 ≤ M) {u : ℝ}
    (hs1 : 3 / 2 ≤ sOfU M u) (hs2 : sOfU M u ≤ Smax M - 3 / 2) :
    cylRho M u = rS M (sOfU M u) := by
  have hS : (86 : ℝ) ≤ Smax M := by
    unfold Smax
    have hm : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hu1 : -1 < u := by
    unfold sOfU at hs1; by_contra hle
    have : (Smax M / 2) * (u + 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith only [hS]) (by linarith)
    linarith
  have hu2 : u < 1 := by
    unfold sOfU at hs2; by_contra hge
    have : Smax M ≤ (Smax M / 2) * (u + 1) := by nlinarith
    linarith
  have hsq_pos : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr (by nlinarith only [hu1, hu2])
  unfold cylRho profR scaleU
  rw [bump_eq_one (by norm_num) (by linarith only [hS]) hs1 hs2, mul_one, add_sub_cancel]
  field_simp [ne_of_gt hsq_pos]

lemma scaleU_continuous (M : ℕ) (hM : 4 ≤ M) : Continuous (scaleU M) := by
  have hS : (86 : ℝ) ≤ Smax M := by
    unfold Smax
    have hm : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hs_cont : Continuous (sOfU M) := continuous_const.mul (continuous_id.add continuous_const)
  have hb_cont : Continuous (fun u => bump (1/2) (3/2) (Smax M - 3/2) (Smax M - 1/2) (sOfU M u)) :=
    (bump_contDiff _ _ _ _).continuous.comp hs_cont
  rw [continuous_iff_continuousAt]
  intro u₀
  by_cases hmid : |u₀| < 1 - 1 / (2 * Smax M)
  · have hpos_eps : 0 < 1 / (2 * Smax M) := by positivity
    have hu_lt1 : |u₀| < 1 := lt_trans hmid (by linarith only [hpos_eps])
    have hbounds1 := abs_lt.mp hu_lt1
    have hsq_ne : Real.sqrt (1 - u₀ ^ 2) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (by nlinarith only [hbounds1.1, hbounds1.2]))
    have hsqrt_cont : ContinuousAt (fun u : ℝ => Real.sqrt (1 - u ^ 2)) u₀ :=
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))).continuousAt
    exact continuousAt_const.add (((continuousAt_const.div hsqrt_cont hsq_ne).sub continuousAt_const).mul
      hb_cont.continuousAt)
  · have hmid' : 1 - 1 / (2 * Smax M) ≤ |u₀| := le_of_not_gt hmid
    have h_ev : (fun _ : ℝ => (1 : ℝ)) =ᶠ[nhds u₀] scaleU M := by
      rcases le_or_gt (1 - 1 / (2 * Smax M)) u₀ with hhi | hlo
      · have hopen : IsOpen {u : ℝ | 1 - 1 / Smax M < u} := isOpen_lt continuous_const continuous_id
        have hu₀_in : 1 - 1 / Smax M < u₀ := by
          have : 1 / (2 * Smax M) < 1 / Smax M := div_lt_div_of_pos_left one_pos (by linarith) (by linarith)
          linarith
        filter_upwards [hopen.mem_nhds hu₀_in] with u hu
        change 1 - 1 / Smax M < u at hu
        have hge : Smax M - 1 / 2 ≤ sOfU M u := by
          unfold sOfU
          have hmul : (Smax M / 2) * (2 - 1 / Smax M) < (Smax M / 2) * (u + 1) :=
            mul_lt_mul_of_pos_left (by linarith) (by linarith)
          have hsimp : (Smax M / 2) * (2 - 1 / Smax M) = Smax M - 1 / 2 := by
            field_simp [show Smax M ≠ 0 by linarith]
          linarith
        change (1 : ℝ) = scaleU M u; unfold scaleU
        rw [bump_eq_zero_of_ge (by linarith) hge, mul_zero, add_zero]
      · have hle : u₀ ≤ -(1 - 1 / (2 * Smax M)) := by
          rcases abs_cases u₀ with ⟨hueq, _⟩ | ⟨hueq, _⟩ <;> linarith only [hmid', hlo, hueq]
        have hopen : IsOpen {u : ℝ | u < -1 + 1 / Smax M} := isOpen_lt continuous_id continuous_const
        have hu₀_in : u₀ < -1 + 1 / Smax M := by
          have : 1 / (2 * Smax M) < 1 / Smax M := div_lt_div_of_pos_left one_pos (by linarith) (by linarith)
          linarith
        filter_upwards [hopen.mem_nhds hu₀_in] with u hu
        change u < -1 + 1 / Smax M at hu
        have hle' : sOfU M u ≤ 1 / 2 := by
          unfold sOfU
          have hmul : (Smax M / 2) * (u + 1) < (Smax M / 2) * (1 / Smax M) :=
            mul_lt_mul_of_pos_left (by linarith) (by linarith)
          have hsimp : (Smax M / 2) * (1 / Smax M) = 1 / 2 := by
            field_simp [show Smax M ≠ 0 by linarith]
          linarith
        change (1 : ℝ) = scaleU M u; unfold scaleU
        rw [bump_eq_zero_of_le (by norm_num) hle', mul_zero, add_zero]
    exact continuousAt_const.congr h_ev

lemma ribbonAmbient_continuous {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool) :
    Continuous (ribbonAmbient c) := by
  have hs : Continuous (sOfU M) := continuous_const.mul (continuous_id.add continuous_const)
  have htj : ∀ j : Fin M, Continuous (fun u => tj j (sOfU M u)) := fun j => hs.sub continuous_const
  have hx : Continuous (profX M) := by
    unfold profX xS termX
    apply continuous_finsetSum; intro j _
    exact ((continuous_const.mul (((bump_contDiff _ _ _ _).continuous.comp (htj j)).add
      ((bump_contDiff _ _ _ _).continuous.comp (htj j)))).add
      (continuous_const.mul ((bump_contDiff _ _ _ _).continuous.comp (htj j)))).add
      (continuous_const.mul ((bump_contDiff _ _ _ _).continuous.comp (htj j)))
  have hz : Continuous (profZ c) := by
    unfold profZ zS termZ
    refine (continuous_const.mul hs).add (continuous_finsetSum _ fun j _ => ?_)
    exact (continuous_const.sub (continuous_const.mul hs)).mul ((bump_contDiff _ _ _ _).continuous.comp (htj j))
  have hw : Continuous (profW c) := by
    unfold profW wS termW
    apply continuous_finsetSum; intro j _
    exact (continuous_const.mul ((htj j).sub continuous_const)).mul ((bump_contDiff _ _ _ _).continuous.comp (htj j))
  have hR : Continuous (profR M) := by
    unfold profR rS termRSub
    refine (continuous_const.sub (continuous_finsetSum _ fun j _ => ?_)).mul (scaleU_continuous M hM)
    exact continuous_const.mul ((bump_contDiff _ _ _ _).continuous.comp (htj j))
  unfold ribbonAmbient cylAmbient
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi; intro i
  have hc : ∀ j : Fin 3, Continuous (fun u : E3 => u j) :=
    fun j => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j
  fin_cases i
  · exact (hx.comp (hc 2)).add ((hR.comp (hc 2)).mul (hc 0))
  · exact (continuous_const).add ((hR.comp (hc 2)).mul (hc 1))
  · exact hz.comp (hc 2)
  · exact hw.comp (hc 2)

-- Membership characterization for ribbonEmbed and SigmaSet
def SigmaSet {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) : Set E4 :=
  ribbonAmbient c '' Metric.closedBall (0 : E3) 1

lemma mem_range_ribbonEmbed_imp {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) {P : E4}
    (hP : P ∈ Set.range (ribbonEmbed c)) :
    ∃ u ∈ Set.Icc (-1 : ℝ) 1, P 2 = profZ c u ∧ P 3 = profW c u ∧
      (P 0 - profX M u) ^ 2 + (P 1) ^ 2 = (cylRho M u) ^ 2 := by
  rcases hP with ⟨q, rfl⟩
  have hnorm : ‖q.val‖ ^ 2 = 1 := by
    have h1 : ‖q.val‖ = 1 := by have hp := q.property; rwa [Metric.mem_sphere, dist_zero_right] at hp
    rw [h1]; norm_num
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hnorm
  simp only [Real.norm_eq_abs, sq_abs] at hnorm
  let u := q.val 2
  have hu : u ∈ Set.Icc (-1 : ℝ) 1 :=
    abs_le.mp (abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [sq_nonneg (q.val 0), sq_nonneg (q.val 1)]))
  refine ⟨u, hu, rfl, rfl, ?_⟩
  change (profX M u + profR M u * q.val 0 - profX M u) ^ 2 + (0 + profR M u * q.val 1) ^ 2 =
    (profR M u * Real.sqrt (1 - u ^ 2)) ^ 2
  have h1 : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  calc (profX M u + profR M u * q.val 0 - profX M u) ^ 2 + (0 + profR M u * q.val 1) ^ 2
      = (profR M u) ^ 2 * ((q.val 0) ^ 2 + (q.val 1) ^ 2) := by ring
    _ = (profR M u) ^ 2 * (1 - u ^ 2) := by rw [show (q.val 0)^2 + (q.val 1)^2 = 1 - u^2 by linarith]
    _ = (profR M u) ^ 2 * (Real.sqrt (1 - u ^ 2)) ^ 2 := by rw [Real.sq_sqrt h1]
    _ = (profR M u * Real.sqrt (1 - u ^ 2)) ^ 2 := by ring

lemma mem_range_ribbonEmbed_of_eq {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool)
    {P : E4} {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1)
    (hZ : P 2 = profZ c u) (hW : P 3 = profW c u)
    (hR_eq : (P 0 - profX M u) ^ 2 + (P 1) ^ 2 = (cylRho M u) ^ 2) :
    P ∈ Set.range (ribbonEmbed c) := by
  have hRpos := profR_pos M hM u hu
  have hRne : profR M u ≠ 0 := ne_of_gt hRpos
  let q0 := (P 0 - profX M u) / profR M u
  let q1 := P 1 / profR M u
  let qv : E3 := WithLp.toLp 2 ![q0, q1, u]
  have h1 : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have hq_sq : q0 ^ 2 + q1 ^ 2 + u ^ 2 = 1 := by
    have hmul : (profR M u) ^ 2 * (q0 ^ 2 + q1 ^ 2) = (profR M u) ^ 2 * (1 - u ^ 2) := by
      calc (profR M u) ^ 2 * (q0 ^ 2 + q1 ^ 2)
          = (P 0 - profX M u) ^ 2 + (P 1) ^ 2 := by dsimp only [q0, q1]; field_simp [hRne]
        _ = (profR M u * Real.sqrt (1 - u ^ 2)) ^ 2 := hR_eq
        _ = (profR M u) ^ 2 * (Real.sqrt (1 - u ^ 2)) ^ 2 := by ring
        _ = (profR M u) ^ 2 * (1 - u ^ 2) := by rw [Real.sq_sqrt h1]
    have hxy := mul_left_cancel₀ (pow_ne_zero 2 hRne) hmul
    linarith
  have hq_mem : qv ∈ S2 := by
    rw [Metric.mem_sphere, dist_zero_right]
    have hnsq : ‖qv‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simpa [qv, Real.norm_eq_abs, sq_abs] using hq_sq
    nlinarith [norm_nonneg qv]
  refine ⟨⟨qv, hq_mem⟩, ?_⟩
  ext i; fin_cases i
  · change profX M u + profR M u * q0 = P 0; dsimp only [q0]; field_simp [hRne]; ring
  · change 0 + profR M u * q1 = P 1; dsimp only [q1]; field_simp [hRne]; ring
  · exact hZ.symm
  · exact hW.symm

lemma mem_SigmaSet_iff {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool) (P : E4) :
    P ∈ SigmaSet c ↔
      ∃ u ∈ Set.Icc (-1 : ℝ) 1, P 2 = profZ c u ∧ P 3 = profW c u ∧
        (P 0 - profX M u) ^ 2 + (P 1) ^ 2 ≤ (cylRho M u) ^ 2 := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hnorm : ‖q‖ ^ 2 ≤ 1 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hq
      nlinarith [norm_nonneg q]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hnorm
    simp only [Real.norm_eq_abs, sq_abs] at hnorm
    let u := q 2
    have hu : u ∈ Set.Icc (-1 : ℝ) 1 :=
      abs_le.mp (abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]))
    refine ⟨u, hu, rfl, rfl, ?_⟩
    change (profX M u + profR M u * q 0 - profX M u) ^ 2 + (0 + profR M u * q 1) ^ 2 ≤
      (profR M u * Real.sqrt (1 - u ^ 2)) ^ 2
    have h1 : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    calc (profX M u + profR M u * q 0 - profX M u) ^ 2 + (0 + profR M u * q 1) ^ 2
        = (profR M u) ^ 2 * ((q 0) ^ 2 + (q 1) ^ 2) := by ring
      _ ≤ (profR M u) ^ 2 * (1 - u ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ = (profR M u) ^ 2 * (Real.sqrt (1 - u ^ 2)) ^ 2 := by rw [Real.sq_sqrt h1]
      _ = (profR M u * Real.sqrt (1 - u ^ 2)) ^ 2 := by ring
  · rintro ⟨u, hu, hZ, hW, hR_le⟩
    have hRpos := profR_pos M hM u hu
    have hRne : profR M u ≠ 0 := ne_of_gt hRpos
    let q0 := (P 0 - profX M u) / profR M u
    let q1 := P 1 / profR M u
    let qv : E3 := WithLp.toLp 2 ![q0, q1, u]
    have h1 : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hq_sq : q0 ^ 2 + q1 ^ 2 + u ^ 2 ≤ 1 := by
      have hmul : (profR M u) ^ 2 * (q0 ^ 2 + q1 ^ 2) ≤ (profR M u) ^ 2 * (1 - u ^ 2) := by
        calc (profR M u) ^ 2 * (q0 ^ 2 + q1 ^ 2)
            = (P 0 - profX M u) ^ 2 + (P 1) ^ 2 := by dsimp only [q0, q1]; field_simp [hRne]
          _ ≤ (profR M u * Real.sqrt (1 - u ^ 2)) ^ 2 := hR_le
          _ = (profR M u) ^ 2 * (1 - u ^ 2) := by rw [mul_pow, Real.sq_sqrt h1]
      have hxy := le_of_mul_le_mul_left hmul (sq_pos_of_pos hRpos)
      linarith
    have hq_mem : qv ∈ Metric.closedBall (0 : E3) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hnsq : ‖qv‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simpa [qv, Real.norm_eq_abs, sq_abs] using hq_sq
      nlinarith [norm_nonneg qv]
    refine ⟨qv, hq_mem, ?_⟩
    ext i; fin_cases i
    · change profX M u + profR M u * q0 = P 0; dsimp only [q0]; field_simp [hRne]; ring
    · change 0 + profR M u * q1 = P 1; dsimp only [q1]; field_simp [hRne]; ring
    · exact hZ.symm
    · exact hW.symm

lemma high_Y_not_mem_Sigma {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool) {P : E4}
    (hY : 1 < P 1) : P ∉ SigmaSet c := by
  rw [mem_SigmaSet_iff hM c P]
  rintro ⟨u, hu, _, _, hle⟩
  have hρ_le : cylRho M u ≤ 1 := le_trans (rho_le_rS M hu) (rS_bounds M (sOfU M u)).2
  have hρ_nn : 0 ≤ cylRho M u := mul_nonneg (le_of_lt (profR_pos M hM u hu)) (Real.sqrt_nonneg _)
  nlinarith [sq_nonneg (P 0 - profX M u)]

lemma high_Y_not_mem_range {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool) {P : E4}
    (hY : 1 < P 1) : P ∉ Set.range (ribbonEmbed c) := by
  intro hmem
  apply high_Y_not_mem_Sigma hM c hY
  rcases hmem with ⟨q, rfl⟩
  refine ⟨q.val, ?_, rfl⟩
  rw [Metric.mem_closedBall]
  exact le_of_eq q.property

-- Chart definitions
inductive Chart (M : ℕ) : Type
  | ext : Chart M
  | zChart : Fin (M + 1) → Chart M
  | wIn : Fin M → Chart M
  | wOut : Fin M → Chart M
  | cross : Fin M → Chart M

def zLo (M : ℕ) (k : Fin (M + 1)) : ℝ :=
  if k.val = 0 then 0 else 20 * (((k.val - 1 : ℕ) : ℝ)) + 59 / 4

def zHi (M : ℕ) (k : Fin (M + 1)) : ℝ :=
  if k.val = M then Smax M else 20 * (k.val : ℝ) + 37 / 4

def tjW {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (j : Fin M) (W : ℝ) : ℝ :=
  10 + W / (10 * sw c j)

def sW {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (j : Fin M) (W : ℝ) : ℝ :=
  20 * (j.val : ℝ) + 2 + tjW c j W

def chartE4 {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) : Chart M → Set E4
  | .ext => (SigmaSet c)ᶜ
  | .zChart k =>
      {P | let sZ := P 2 / hSlope M
           let uZ := uOfS M sZ
           zLo M k < sZ ∧ sZ < zHi M k ∧
           (P 0 - profX M uZ) ^ 2 + (P 1) ^ 2 < (cylRho M uZ) ^ 2 ∧
           |P 3 - profW c uZ| < 1 / 2 ∧
           ∀ j : Fin M, 1 / 100 < (P 0) ^ 2 + (P 1) ^ 2 ∨ P 2 ≠ zp c j}
  | .wIn j =>
      {P | let tW := tjW c j (P 3)
           let s := sW c j (P 3)
           143 / 20 < tW ∧ tW < 99 / 10 ∧
           (P 0 - xS M s) ^ 2 + (P 1) ^ 2 < 1 / 100 ∧
           |P 2 - zS c s| < 1 / 2}
  | .wOut j =>
      {P | let tW := tjW c j (P 3)
           let s := sW c j (P 3)
           101 / 10 < tW ∧ tW < 257 / 20 ∧
           (P 0 - xS M s) ^ 2 + (P 1) ^ 2 < 1 / 100 ∧
           |P 2 - zS c s| < 1 / 2}
  | .cross j =>
      {P | |P 3| < 2 ∧ (P 0) ^ 2 + (P 1) ^ 2 < 1 / 100 ∧ |P 2 - zp c j| < 1}

def chartSet {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (i : Chart M) : Set (Comp c) :=
  Subtype.val ⁻¹' chartE4 c i

def genG {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (v : Fin (M + 1)) : PresentedGroup (LinRels c) :=
  PresentedGroup.of (rels := LinRels c) v

def pot {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) : Chart M → Comp c → PresentedGroup (LinRels c)
  | .ext, _ => 1
  | .zChart k, P =>
      if P.val 3 < profW c (uOfS M (P.val 2 / hSlope M)) then 1 else genG c k
  | .wIn j, P =>
      if 0 < sw c j * (P.val 2 - zS c (sW c j (P.val 3))) then 1 else genG c j.castSucc
  | .wOut j, P =>
      if 0 < sw c j * (P.val 2 - zS c (sW c j (P.val 3))) then 1 else genG c j.succ
  | .cross j, P =>
      let tf := if (c j).2 then (if zp c j < P.val 2 then 1 else genG c j.castSucc)
                else (if P.val 2 < zp c j then 1 else genG c j.succ)
      let bf := if P.val 3 < 0 then 1 else genG c (c j).1
      tf * bf

def cocycleG {M : ℕ} (c : Fin M → Fin (M + 1) × Bool)
    (i₁ i₂ : Chart M) (P : Comp c) : PresentedGroup (LinRels c) :=
  pot c i₁ P * (pot c i₂ P)⁻¹

-- Continuity helpers for open charts
lemma xS_continuous (M : ℕ) : Continuous (xS M) := by
  unfold xS termX tj
  apply continuous_finsetSum; intro j _
  have htj : Continuous (fun s : ℝ => s - (20 * (j.val : ℝ) + 2)) := continuous_id.sub continuous_const
  exact ((continuous_const.mul (((bump_contDiff _ _ _ _).continuous.comp htj).add
    ((bump_contDiff _ _ _ _).continuous.comp htj))).add
    (continuous_const.mul ((bump_contDiff _ _ _ _).continuous.comp htj))).add
    (continuous_const.mul ((bump_contDiff _ _ _ _).continuous.comp htj))

lemma zS_continuous {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) : Continuous (zS c) := by
  unfold zS termZ tj
  refine (continuous_const.mul continuous_id).add (continuous_finsetSum _ fun j _ => ?_)
  have htj : Continuous (fun s : ℝ => s - (20 * (j.val : ℝ) + 2)) := continuous_id.sub continuous_const
  exact (continuous_const.sub (continuous_const.mul continuous_id)).mul ((bump_contDiff _ _ _ _).continuous.comp htj)

lemma wS_continuous {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) : Continuous (wS c) := by
  unfold wS termW tj
  apply continuous_finsetSum; intro j _
  have htj : Continuous (fun s : ℝ => s - (20 * (j.val : ℝ) + 2)) := continuous_id.sub continuous_const
  exact (continuous_const.mul (htj.sub continuous_const)).mul ((bump_contDiff _ _ _ _).continuous.comp htj)

lemma cylRho_continuous (M : ℕ) (hM : 4 ≤ M) : Continuous (cylRho M) := by
  have hs : Continuous (sOfU M) := continuous_const.mul (continuous_id.add continuous_const)
  have hrS : Continuous (rS M) := by
    unfold rS termRSub tj
    refine continuous_const.sub (continuous_finsetSum _ fun j _ => ?_)
    exact continuous_const.mul ((bump_contDiff _ _ _ _).continuous.comp (continuous_id.sub continuous_const))
  have hR : Continuous (profR M) := (hrS.comp hs).mul (scaleU_continuous M hM)
  exact hR.mul (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2)))

lemma chartSet_isOpen {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool) (i : Chart M) :
    IsOpen (chartSet c i) := by
  apply IsOpen.preimage continuous_subtype_val
  have pC : ∀ a : Fin 4, Continuous (fun P : E4 => P a) :=
    fun a => PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) a
  have hs : Continuous (sOfU M) := continuous_const.mul (continuous_id.add continuous_const)
  cases i with
  | ext =>
    exact ((isCompact_closedBall (0 : E3) 1).image (ribbonAmbient_continuous hM c)).isClosed.isOpen_compl
  | zChart k =>
    have csZ : Continuous (fun P : E4 => P 2 / hSlope M) := (pC 2).div_const _
    have cuZ : Continuous (fun P : E4 => uOfS M (P 2 / hSlope M)) :=
      ((continuous_const.mul csZ).div_const _).sub continuous_const
    have cX : Continuous (fun P : E4 => profX M (uOfS M (P 2 / hSlope M))) :=
      ((xS_continuous M).comp hs).comp cuZ
    have cW : Continuous (fun P : E4 => profW c (uOfS M (P 2 / hSlope M))) :=
      ((wS_continuous c).comp hs).comp cuZ
    have cRho : Continuous (fun P : E4 => cylRho M (uOfS M (P 2 / hSlope M))) :=
      (cylRho_continuous M hM).comp cuZ
    have h1 : IsOpen {P : E4 | zLo M k < P 2 / hSlope M} := isOpen_lt continuous_const csZ
    have h2 : IsOpen {P : E4 | P 2 / hSlope M < zHi M k} := isOpen_lt csZ continuous_const
    have h3 : IsOpen {P : E4 | (P 0 - profX M (uOfS M (P 2 / hSlope M))) ^ 2 + (P 1) ^ 2 <
        (cylRho M (uOfS M (P 2 / hSlope M))) ^ 2} :=
      isOpen_lt ((((pC 0).sub cX).pow 2).add ((pC 1).pow 2)) (cRho.pow 2)
    have h4 : IsOpen {P : E4 | |P 3 - profW c (uOfS M (P 2 / hSlope M))| < 1 / 2} :=
      isOpen_lt (continuous_abs.comp ((pC 3).sub cW)) continuous_const
    have h5 : IsOpen {P : E4 | ∀ j : Fin M, 1 / 100 < (P 0) ^ 2 + (P 1) ^ 2 ∨ P 2 ≠ zp c j} := by
      have heq_set : {P : E4 | ∀ j : Fin M, 1 / 100 < (P 0) ^ 2 + (P 1) ^ 2 ∨ P 2 ≠ zp c j} =
          ⋂ j : Fin M, {P : E4 | 1 / 100 < (P 0) ^ 2 + (P 1) ^ 2 ∨ P 2 ≠ zp c j} := by
        ext P; simp
      rw [heq_set]
      apply isOpen_iInter_of_finite; intro j
      exact (isOpen_lt continuous_const (((pC 0).pow 2).add ((pC 1).pow 2))).union
        (isOpen_ne_fun (pC 2) continuous_const)
    exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
  | wIn j =>
    have ctW : Continuous (fun P : E4 => tjW c j (P 3)) := continuous_const.add ((pC 3).div_const _)
    have csW : Continuous (fun P : E4 => sW c j (P 3)) := continuous_const.add ctW
    exact (isOpen_lt continuous_const ctW).inter ((isOpen_lt ctW continuous_const).inter
      ((isOpen_lt ((((pC 0).sub ((xS_continuous M).comp csW)).pow 2).add ((pC 1).pow 2)) continuous_const).inter
        (isOpen_lt (continuous_abs.comp ((pC 2).sub ((zS_continuous c).comp csW))) continuous_const)))
  | wOut j =>
    have ctW : Continuous (fun P : E4 => tjW c j (P 3)) := continuous_const.add ((pC 3).div_const _)
    have csW : Continuous (fun P : E4 => sW c j (P 3)) := continuous_const.add ctW
    exact (isOpen_lt continuous_const ctW).inter ((isOpen_lt ctW continuous_const).inter
      ((isOpen_lt ((((pC 0).sub ((xS_continuous M).comp csW)).pow 2).add ((pC 1).pow 2)) continuous_const).inter
        (isOpen_lt (continuous_abs.comp ((pC 2).sub ((zS_continuous c).comp csW))) continuous_const)))
  | cross j =>
    exact (isOpen_lt (continuous_abs.comp (pC 3)) continuous_const).inter
      ((isOpen_lt (((pC 0).pow 2).add ((pC 1).pow 2)) continuous_const).inter
        (isOpen_lt (continuous_abs.comp ((pC 2).sub continuous_const)) continuous_const))

-- Geometric evaluation lemmas on zChart, wIn, wOut, cross
lemma zChart_props {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool)
    (k : Fin (M + 1)) {sZ : ℝ} (hlo : zLo M k < sZ) (hhi : sZ < zHi M k) :
    0 < sZ ∧ sZ < Smax M ∧ uOfS M sZ ∈ Set.Icc (-1 : ℝ) 1 ∧
      (∀ m : Fin M, tj m sZ < 29 / 4 ∨ 51 / 4 < tj m sZ) ∧
      zS c sZ = hSlope M * sZ := by
  have hM_r : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hk_le : (k.val : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Nat.le_of_lt_succ k.isLt)
  have hs0 : 0 < sZ := by
    unfold zLo at hlo
    split_ifs at hlo with hk0
    · exact hlo
    · have : (0 : ℝ) ≤ (((k.val - 1 : ℕ) : ℝ)) := Nat.cast_nonneg _
      linarith
  have hsS : sZ < Smax M := by
    unfold zHi at hhi
    split_ifs at hhi with hkM
    · exact hhi
    · have hlt : k.val < M := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) hkM
      have : ((k.val : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
      unfold Smax; linarith
  have hu : uOfS M sZ ∈ Set.Icc (-1 : ℝ) 1 := by
    have hSp : 0 < Smax M := by unfold Smax; positivity
    unfold uOfS
    constructor
    · have : 0 ≤ 2 * sZ / Smax M := div_nonneg (by linarith) (le_of_lt hSp)
      linarith
    · have : 2 * sZ / Smax M ≤ 2 := (div_le_iff₀ hSp).mpr (by linarith)
      linarith
  have htj : ∀ m : Fin M, tj m sZ < 29 / 4 ∨ 51 / 4 < tj m sZ := by
    intro m
    unfold tj
    by_cases hlt : m.val < k.val
    · right
      have hk0 : k.val ≠ 0 := by omega
      unfold zLo at hlo; rw [if_neg hk0] at hlo
      have hle : (m.val : ℝ) ≤ (((k.val - 1 : ℕ) : ℝ)) := by exact_mod_cast (Nat.le_pred_of_lt hlt)
      linarith
    · left
      have hge : k.val ≤ m.val := Nat.le_of_not_lt hlt
      have hkM : k.val ≠ M := by have := m.isLt; omega
      unfold zHi at hhi; rw [if_neg hkM] at hhi
      have hge' : (k.val : ℝ) ≤ (m.val : ℝ) := by exact_mod_cast hge
      linarith
  have hz : zS c sZ = hSlope M * sZ := by
    unfold zS
    have hsum : ∑ m : Fin M, termZ c m sZ = 0 := by
      apply Finset.sum_eq_zero; intro m _
      apply termZ_zero
      rcases htj m with h1 | h2
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rw [hsum, add_zero]
  exact ⟨hs0, hsS, hu, htj, hz⟩

lemma wWindow_props {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool)
    (j : Fin M) {W : ℝ} (hlo : 13 / 2 ≤ tjW c j W) (hhi : tjW c j W ≤ 27 / 2) :
    let s := sW c j W
    tj j s = tjW c j W ∧ 3 / 2 ≤ s ∧ s ≤ Smax M - 3 / 2 ∧
      uOfS M s ∈ Set.Icc (-1 : ℝ) 1 ∧
      wS c s = W ∧ rS M s = 1 / 10 ∧ cylRho M (uOfS M s) = 1 / 10 := by
  intro s
  have hj_le : ((j.val : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt j.isLt)
  have htj_eq : tj j s = tjW c j W := by unfold tj s sW; ring
  have hs_lo : 3 / 2 ≤ s := by unfold s sW; linarith
  have hs_hi : s ≤ Smax M - 3 / 2 := by unfold s sW Smax; linarith
  have hSp : 0 < Smax M := by unfold Smax; positivity
  have hu : uOfS M s ∈ Set.Icc (-1 : ℝ) 1 := by
    unfold uOfS
    constructor
    · have : 0 ≤ 2 * s / Smax M := div_nonneg (by linarith) (le_of_lt hSp)
      linarith
    · have : 2 * s / Smax M ≤ 2 := (div_le_iff₀ hSp).mpr (by linarith)
      linarith
  have hw : wS c s = W := by
    rw [wS_eq_termW c j s (by linarith) (by linarith)]
    unfold termW
    rw [htj_eq, bump_eq_one (by norm_num) (by norm_num) hlo hhi, mul_one]
    unfold tjW
    have hsw : sw c j ≠ 0 := sw_ne_zero c j
    field_simp [hsw]; ring
  have hr : rS M s = 1 / 10 := by
    rw [rS_eq_single j s (by linarith) (by linarith)]
    unfold termRSub
    rw [htj_eq, bump_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith)]; norm_num
  have hρ : cylRho M (uOfS M s) = 1 / 10 := by
    have h1 := rho_eq_rS_of_mid M hM (u := uOfS M s) (by rw [sOfU_uOfS]; exact hs_lo)
      (by rw [sOfU_uOfS]; exact hs_hi)
    rw [h1, sOfU_uOfS, hr]
  exact ⟨htj_eq, hs_lo, hs_hi, hu, hw, hr, hρ⟩

lemma chartSet_covers {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool) (P : Comp c) :
    ∃ i : Chart M, P ∈ chartSet c i := by
  by_cases hSig : P.val ∈ SigmaSet c
  · obtain ⟨u, hu, hZ, hW, hR_le⟩ := (mem_SigmaSet_iff hM c P.val).mp hSig
    have hR_ne : (P.val 0 - profX M u) ^ 2 + (P.val 1) ^ 2 ≠ (cylRho M u) ^ 2 :=
      fun heq => P.property (mem_range_ribbonEmbed_of_eq hM c hu hZ hW heq)
    have hR_lt : (P.val 0 - profX M u) ^ 2 + (P.val 1) ^ 2 < (cylRho M u) ^ 2 :=
      lt_of_le_of_ne hR_le hR_ne
    have hu_open : -1 < u ∧ u < 1 := by
      have hsq_nn : 0 ≤ (P.val 0 - profX M u) ^ 2 + (P.val 1) ^ 2 := by positivity
      have hρ_ne : cylRho M u ≠ 0 := fun h0 => by rw [h0] at hR_lt; linarith
      constructor
      · refine lt_of_le_of_ne hu.1 fun h => hρ_ne ?_
        unfold cylRho; rw [← h]; norm_num
      · refine lt_of_le_of_ne hu.2 fun h => hρ_ne ?_
        unfold cylRho; rw [h]; norm_num
    let s := sOfU M u
    have hSp : 0 < Smax M := by unfold Smax; positivity
    have hs0 : 0 < s := by dsimp only [s]; unfold sOfU; nlinarith [hu_open.1]
    have hsS : s < Smax M := by dsimp only [s]; unfold sOfU; nlinarith [hu_open.2]
    have hu_eq : uOfS M s = u := uOfS_sOfU u
    by_cases hw_win : ∃ j : Fin M, 143 / 20 < tj j s ∧ tj j s < 257 / 20
    · obtain ⟨j, hj1, hj2⟩ := hw_win
      have hj_le : ((j.val : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt j.isLt)
      have hW_eval : P.val 3 = (10 * sw c j) * (tj j s - 10) := by
        rw [hW]; change wS c s = _
        rw [wS_eq_termW c j s (by linarith) (by linarith)]
        unfold termW
        rw [bump_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith), mul_one]
      have htjW_eq : tjW c j (P.val 3) = tj j s := by
        unfold tjW; rw [hW_eval]
        have hsw : sw c j ≠ 0 := sw_ne_zero c j
        field_simp [hsw]; ring
      have hsW_eq : sW c j (P.val 3) = s := by
        unfold sW; rw [htjW_eq]; unfold tj; ring
      have hr_10 : cylRho M u = 1 / 10 := by
        rw [rho_eq_rS_of_mid M hM (by dsimp only [s] at *; unfold tj at hj1; linarith)
            (by dsimp only [s] at *; unfold tj at hj2; unfold Smax; linarith)]
        change rS M s = 1 / 10
        rw [rS_eq_single j s (by linarith) (by linarith)]
        unfold termRSub
        rw [bump_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith)]; norm_num
      by_cases h_in : tj j s ≤ 98 / 10
      · refine ⟨.wIn j, ?_⟩
        change P.val ∈ chartE4 c (.wIn j); dsimp only [chartE4]
        rw [Set.mem_setOf_eq, htjW_eq, hsW_eq, hZ]
        refine ⟨hj1, by linarith, ?_, by unfold profZ; dsimp only [s]; simp⟩
        change (P.val 0 - profX M u) ^ 2 + (P.val 1) ^ 2 < 1 / 100
        rw [hr_10] at hR_lt; linarith
      · by_cases h_out : 102 / 10 ≤ tj j s
        · refine ⟨.wOut j, ?_⟩
          change P.val ∈ chartE4 c (.wOut j); dsimp only [chartE4]
          rw [Set.mem_setOf_eq, htjW_eq, hsW_eq, hZ]
          refine ⟨by linarith, hj2, ?_, by unfold profZ; dsimp only [s]; simp⟩
          change (P.val 0 - profX M u) ^ 2 + (P.val 1) ^ 2 < 1 / 100
          rw [hr_10] at hR_lt; linarith
        · refine ⟨.cross j, ?_⟩
          change P.val ∈ chartE4 c (.cross j); dsimp only [chartE4]
          have hmid1 : 98 / 10 < tj j s := lt_of_not_ge h_in
          have hmid2 : tj j s < 102 / 10 := lt_of_not_ge h_out
          have hW_lt : |P.val 3| < 2 := by
            rw [hW_eval, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_sw, mul_one]
            have : |tj j s - 10| < 1 / 5 := abs_lt.mpr ⟨by linarith, by linarith⟩
            linarith
          have hx0 : profX M u = 0 := by
            change xS M s = 0
            rw [xS_eq_termX j s (by linarith) (by linarith)]
            unfold termX
            rw [bump_eq_zero_of_ge (by norm_num) (by linarith : (46/5 : ℝ) ≤ tj j s),
                bump_eq_zero_of_le (by norm_num) (by linarith : tj j s ≤ 54/5),
                bump_eq_zero_of_ge (by norm_num) (by linarith : (71/10 : ℝ) ≤ tj j s),
                bump_eq_zero_of_le (by norm_num) (by linarith : tj j s ≤ 129/10)]
            ring
          have hz_zp : P.val 2 = zp c j := by
            rw [hZ]; change zS c s = zp c j
            rw [zS_eq_single c j s (by linarith) (by linarith)]
            unfold termZ
            rw [bump_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith)]; ring
          refine ⟨hW_lt, ?_, by rw [hz_zp]; simp⟩
          rw [hx0, sub_zero, hr_10] at hR_lt
          linarith
    · have hout : ∀ j : Fin M, tj j s ≤ 143 / 20 ∨ 257 / 20 ≤ tj j s := by
        intro j; by_contra hnj
        exact hw_win ⟨j, lt_of_not_ge fun h1 => hnj (Or.inl h1), lt_of_not_ge fun h2 => hnj (Or.inr h2)⟩
      have hH_pos : 0 < hSlope M := by unfold hSlope; positivity
      have hZ_lin : P.val 2 = hSlope M * s := by
        rw [hZ]; change zS c s = _
        unfold zS
        have h0 : ∑ j : Fin M, termZ c j s = 0 :=
          Finset.sum_eq_zero fun j _ => termZ_zero c j s
            ((hout j).imp (fun h => by linarith) (fun h => by linarith))
        rw [h0, add_zero]
      have hsZ_eq : P.val 2 / hSlope M = s := by
        rw [hZ_lin, mul_div_cancel_left₀ _ (ne_of_gt hH_pos)]
      by_cases hhit_zp : ∃ j : Fin M, (P.val 0) ^ 2 + (P.val 1) ^ 2 ≤ 1 / 100 ∧ P.val 2 = zp c j
      · obtain ⟨j, hxy_le, hZ_zp⟩ := hhit_zp
        have hj_pos : 0 < 4 * ((j.val : ℝ) + 1) := by positivity
        have hj_lt : 4 * ((j.val : ℝ) + 1) < hSlope M := by
          unfold hSlope
          have : (j.val : ℝ) < (M : ℝ) := by exact_mod_cast j.isLt
          linarith
        have hs_bal_lo : 20 * (((c j).1.val : ℕ) : ℝ) + 2 < s := by
          have heq : hSlope M * s = zp c j := by linarith
          unfold zp at heq; nlinarith
        have hs_bal_hi : s < 20 * (((c j).1.val : ℕ) : ℝ) + 3 := by
          have heq : hSlope M * s = zp c j := by linarith
          unfold zp at heq; nlinarith
        have hW0 : P.val 3 = 0 := by
          rw [hW]; change ∑ m : Fin M, termW c m s = 0
          apply Finset.sum_eq_zero; intro m _
          apply termW_zero
          unfold tj
          by_cases hlt : m.val < (c j).1.val
          · right
            have : ((m.val : ℝ) + 1) ≤ (((c j).1.val : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
            linarith
          · left
            have : (((c j).1.val : ℕ) : ℝ) ≤ (m.val : ℝ) := by exact_mod_cast (Nat.le_of_not_lt hlt)
            linarith
        have hxy_ne : (P.val 0) ^ 2 + (P.val 1) ^ 2 ≠ 1 / 100 := by
          intro heq100
          let s_pl : ℝ := 20 * (j.val : ℝ) + 12
          let u_pl : ℝ := uOfS M s_pl
          have hj_le : ((j.val : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt j.isLt)
          have hu_pl : u_pl ∈ Set.Icc (-1 : ℝ) 1 := by
            dsimp only [u_pl]; unfold uOfS
            constructor
            · have : 0 ≤ 2 * s_pl / Smax M := div_nonneg (by dsimp only [s_pl]; positivity) (le_of_lt hSp)
              linarith
            · have : 2 * s_pl / Smax M ≤ 2 := (div_le_iff₀ hSp).mpr (by dsimp only [s_pl]; unfold Smax; linarith)
              linarith
          have hs_pl : sOfU M u_pl = s_pl := sOfU_uOfS s_pl
          have htj_pl : tj j s_pl = 10 := by dsimp only [s_pl]; unfold tj; ring
          have hZ_pl : P.val 2 = profZ c u_pl := by
            rw [hZ_zp]; unfold profZ; rw [hs_pl, zS_eq_single c j s_pl (by linarith) (by linarith)]
            unfold termZ; rw [htj_pl, bump_eq_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; ring
          have hW_pl : P.val 3 = profW c u_pl := by
            rw [hW0]; unfold profW; rw [hs_pl, wS_eq_termW c j s_pl (by linarith) (by linarith)]
            unfold termW; rw [htj_pl]; ring
          have hX_pl : profX M u_pl = 0 := by
            unfold profX; rw [hs_pl, xS_eq_termX j s_pl (by linarith) (by linarith)]
            unfold termX
            rw [htj_pl,
                bump_eq_zero_of_ge (by norm_num) (by norm_num : (46/5 : ℝ) ≤ 10),
                bump_eq_zero_of_le (by norm_num) (by norm_num : (10 : ℝ) ≤ 54/5),
                bump_eq_zero_of_ge (by norm_num) (by norm_num : (71/10 : ℝ) ≤ 10),
                bump_eq_zero_of_le (by norm_num) (by norm_num : (10 : ℝ) ≤ 129/10)]; ring
          have hRho_pl : cylRho M u_pl = 1 / 10 := by
            rw [rho_eq_rS_of_mid M hM (by rw [hs_pl]; dsimp only [s_pl]; linarith)
                (by rw [hs_pl]; dsimp only [s_pl]; unfold Smax; linarith), hs_pl]
            rw [rS_eq_single j s_pl (by linarith) (by linarith)]
            unfold termRSub; rw [htj_pl, bump_eq_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
          apply P.property (mem_range_ribbonEmbed_of_eq hM c hu_pl hZ_pl hW_pl ?_)
          rw [hX_pl, sub_zero, hRho_pl]; linarith
        refine ⟨.cross j, ?_⟩
        change P.val ∈ chartE4 c (.cross j); dsimp only [chartE4]
        exact ⟨by rw [hW0]; norm_num, lt_of_le_of_ne hxy_le hxy_ne, by rw [hZ_zp]; simp⟩
      · have hno_zp : ∀ j : Fin M, 1 / 100 < (P.val 0) ^ 2 + (P.val 1) ^ 2 ∨ P.val 2 ≠ zp c j := by
          intro j; by_contra hnj
          exact hhit_zp ⟨j, le_of_not_gt fun h1 => hnj (Or.inl h1), Classical.not_not.mp fun h2 => hnj (Or.inr h2)⟩
        let k_nat : ℕ := Nat.floor ((s + 6) / 20)
        have h_pos_div : 0 ≤ (s + 6) / 20 := by linarith
        have hk_lt : k_nat < M + 1 := by
          dsimp only [k_nat]
          rw [Nat.floor_lt h_pos_div]
          push_cast; unfold Smax at hsS; linarith
        let k : Fin (M + 1) := ⟨k_nat, hk_lt⟩
        have hfl_le : (k_nat : ℝ) ≤ (s + 6) / 20 := Nat.floor_le h_pos_div
        have hfl_lt : (s + 6) / 20 < (k_nat : ℝ) + 1 := Nat.lt_floor_add_one _
        have hk_lo : zLo M k < s := by
          unfold zLo
          split_ifs with hk0
          · exact hs0
          · have hk1 : 1 ≤ k_nat := Nat.pos_of_ne_zero hk0
            let j_prev : Fin M := ⟨k_nat - 1, by omega⟩
            have hjp_val : (j_prev.val : ℝ) = (k_nat : ℝ) - 1 := by
              dsimp only [j_prev]; rw [Nat.cast_sub hk1]; norm_num
            have htj_prev : 257 / 20 ≤ tj j_prev s := by
              rcases hout j_prev with h1 | h2
              · exfalso; unfold tj at h1; linarith
              · exact h2
            unfold tj at htj_prev
            change 20 * (((k_nat - 1 : ℕ) : ℝ)) + 59 / 4 < s
            have hjp2 : (((k_nat - 1 : ℕ) : ℝ)) = (j_prev.val : ℝ) := rfl
            linarith
        have hk_hi : s < zHi M k := by
          unfold zHi
          split_ifs with hkM
          · exact hsS
          · have hk_ltM : k_nat < M := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk_lt) hkM
            let j_curr : Fin M := ⟨k_nat, hk_ltM⟩
            have htj_curr : tj j_curr s ≤ 143 / 20 := by
              rcases hout j_curr with h1 | h2
              · exact h1
              · exfalso; unfold tj at h2; change (k_nat : ℝ) ≤ _ at hfl_le; dsimp only [j_curr] at h2; linarith
            unfold tj at htj_curr; dsimp only [j_curr] at htj_curr
            change s < 20 * (k_nat : ℝ) + 37 / 4
            linarith
        refine ⟨.zChart k, ?_⟩
        change P.val ∈ chartE4 c (.zChart k)
        dsimp only [chartE4]
        rw [Set.mem_setOf_eq, hsZ_eq, hu_eq, hW]
        exact ⟨hk_lo, hk_hi, hR_lt, by simp, hno_zp⟩
  · exact ⟨.ext, hSig⟩

-- Local constancy of cocycleG on all chart overlaps
lemma zp_sep {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) {j₁ j₂ : Fin M} (hne : j₁ ≠ j₂) :
    4 ≤ |zp c j₁ - zp c j₂| := by
  have hj1_lt : 4 * ((j₁.val : ℝ) + 1) < hSlope M := by
    unfold hSlope
    have : (j₁.val : ℝ) < (M : ℝ) := by exact_mod_cast j₁.isLt
    linarith
  have hj2_lt : 4 * ((j₂.val : ℝ) + 1) < hSlope M := by
    unfold hSlope
    have : (j₂.val : ℝ) < (M : ℝ) := by exact_mod_cast j₂.isLt
    linarith
  unfold zp
  by_cases hv : (c j₁).1.val = (c j₂).1.val
  · rw [hv]
    have hne_val : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · have : ((j₁.val : ℝ) + 1) ≤ (j₂.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
      rw [abs_of_nonpos (by linarith)]; linarith
    · have : ((j₂.val : ℝ) + 1) ≤ (j₁.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt)
      rw [abs_of_nonneg (by linarith)]; linarith
  · rcases lt_or_gt_of_ne hv with hlt | hgt
    · have : (((c j₁).1.val : ℕ) : ℝ) + 1 ≤ (((c j₂).1.val : ℕ) : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hlt)
      rw [abs_of_nonpos (by nlinarith)]; nlinarith
    · have : (((c j₂).1.val : ℕ) : ℝ) + 1 ≤ (((c j₁).1.val : ℕ) : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hgt)
      rw [abs_of_nonneg (by nlinarith)]; nlinarith

lemma wS_ne_zero_window {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) {s : ℝ} (hw : wS c s ≠ 0) :
    ∃ j : Fin M, 4 < tj j s ∧ tj j s < 16 ∧ tj j s ≠ 10 := by
  by_contra hall
  apply hw; unfold wS
  apply Finset.sum_eq_zero; intro j _
  by_cases h416 : 4 < tj j s ∧ tj j s < 16
  · have h10 : tj j s = 10 := by by_contra hne; exact hall ⟨j, h416.1, h416.2, hne⟩
    unfold termW; rw [h10]; ring
  · apply termW_zero
    by_contra hnot
    exact h416 ⟨lt_of_not_ge fun h1 => hnot (Or.inl h1), lt_of_not_ge fun h2 => hnot (Or.inr h2)⟩

lemma outer_x_bounds {M : ℕ} (j : Fin M) {s : ℝ}
    (h416 : 4 < tj j s ∧ tj j s < 16) (hnot : ¬ (17 / 2 ≤ tj j s ∧ tj j s ≤ 23 / 2)) :
    8 * ((j.val : ℝ) + 1) ≤ xS M s ∧ xS M s ≤ 8 * ((j.val : ℝ) + 1) + 2 := by
  rw [xS_eq_termX j s (by linarith) (by linarith)]
  unfold termX
  set t := tj j s
  have hb3_0 := bump_nonneg (18/5) (39/10) (33/5) (71/10) t
  have hb3_1 := bump_le_one (18/5) (39/10) (33/5) (71/10) t
  have hb4_0 := bump_nonneg (129/10) (67/5) (161/10) (82/5) t
  have hb4_1 := bump_le_one (129/10) (67/5) (161/10) (82/5) t
  by_cases hleft : t < 17 / 2
  · rw [bump_eq_one (by norm_num) (by norm_num) (by linarith) (le_of_lt hleft),
        bump_eq_zero_of_le (by norm_num) (by linarith : t ≤ 54 / 5),
        bump_eq_zero_of_le (by norm_num) (by linarith : t ≤ 129 / 10)]
    constructor <;> linarith
  · have hright : 23 / 2 < t := lt_of_not_ge fun h2 => hnot ⟨le_of_not_gt hleft, h2⟩
    rw [bump_eq_zero_of_ge (by norm_num) (by linarith : (46 / 5 : ℝ) ≤ t),
        bump_eq_one (by norm_num) (by norm_num) (le_of_lt hright) (by linarith),
        bump_eq_zero_of_ge (by norm_num) (by linarith : (71 / 10 : ℝ) ≤ t)]
    constructor <;> linarith

lemma lin_rel_true {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (j : Fin M) (h : (c j).2 = true) :
    genG c j.castSucc * genG c (c j).1 = genG c (c j).1 * genG c j.succ := by
  have hm : FreeGroup.of j.castSucc * FreeGroup.mk [c j] *
      (FreeGroup.mk [c j] * FreeGroup.of j.succ)⁻¹ ∈ LinRels c := ⟨j, rfl⟩
  have heq := PresentedGroup.mk_eq_mk_of_mul_inv_mem hm
  have hproj : PresentedGroup.mk (LinRels c) = FreeGroup.lift (genG c) := by
    symm; apply FreeGroup.ext_hom; intro x; rfl
  rw [hproj] at heq
  simp only [map_mul, FreeGroup.lift_apply_of, FreeGroup.lift_mk] at heq
  rcases hcj : c j with ⟨v, b⟩
  have hb : b = true := by rw [hcj] at h; exact h
  subst hb
  simpa [hcj] using heq

lemma lin_rel_false {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (j : Fin M) (h : (c j).2 = false) :
    genG c j.succ * genG c (c j).1 = genG c (c j).1 * genG c j.castSucc := by
  have hm : FreeGroup.of j.castSucc * FreeGroup.mk [c j] *
      (FreeGroup.mk [c j] * FreeGroup.of j.succ)⁻¹ ∈ LinRels c := ⟨j, rfl⟩
  have heq := PresentedGroup.mk_eq_mk_of_mul_inv_mem hm
  have hproj : PresentedGroup.mk (LinRels c) = FreeGroup.lift (genG c) := by
    symm; apply FreeGroup.ext_hom; intro x; rfl
  rw [hproj] at heq
  simp only [map_mul, FreeGroup.lift_apply_of, FreeGroup.lift_mk] at heq
  rcases hcj : c j with ⟨v, b⟩
  have hb : b = false := by rw [hcj] at h; exact h
  subst hb
  simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one] at heq
  have hmul := congrArg (fun g => genG c v * g * genG c v) heq
  simpa [hcj, mul_assoc] using hmul.symm

lemma ext_pot_locConst {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool)
    (i : Chart M) (P : Comp c) (hext : P ∈ chartSet c .ext) (hi : P ∈ chartSet c i) :
    ∃ V, IsOpen V ∧ P ∈ V ∧ ∀ y ∈ V, y ∈ chartSet c i → pot c i y = pot c i P := by
  have pC : ∀ a : Fin 4, Continuous (fun y : Comp c => y.val a) :=
    fun a => (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) a).comp continuous_subtype_val
  have hs : Continuous (sOfU M) := continuous_const.mul (continuous_id.add continuous_const)
  cases i with
  | ext => exact ⟨Set.univ, isOpen_univ, trivial, fun _ _ _ => rfl⟩
  | zChart k =>
    change P.val ∉ SigmaSet c at hext
    rcases hi with ⟨hlo, hhi, hxy, _, _⟩
    obtain ⟨_, _, huZ, _, hz_eq⟩ := zChart_props hM c k hlo hhi
    let uZ_fn : Comp c → ℝ := fun y => uOfS M (y.val 2 / hSlope M)
    have hH_ne : hSlope M ≠ 0 := ne_of_gt (by unfold hSlope; positivity)
    have hZ_P : P.val 2 = profZ c (uZ_fn P) := by
      unfold profZ; rw [sOfU_uOfS, hz_eq]; field_simp [hH_ne]
    have hW_ne : P.val 3 ≠ profW c (uZ_fn P) := fun hW_P =>
      hext ((mem_SigmaSet_iff hM c P.val).mpr ⟨uZ_fn P, huZ, hZ_P, hW_P, le_of_lt hxy⟩)
    have hc_rhs : Continuous (fun y : Comp c => profW c (uZ_fn y)) := by
      have cuZ : Continuous uZ_fn :=
        ((continuous_const.mul ((pC 2).div_const _)).div_const _).sub continuous_const
      exact ((wS_continuous c).comp hs).comp cuZ
    rcases lt_or_gt_of_ne hW_ne with hlt | hgt
    · refine ⟨{y | y.val 3 < profW c (uZ_fn y)}, isOpen_lt (pC 3) hc_rhs, hlt, ?_⟩
      intro y hy _; change y.val 3 < profW c (uZ_fn y) at hy
      change pot c (.zChart k) y = pot c (.zChart k) P
      dsimp only [pot, uZ_fn] at hy hlt ⊢; rw [if_pos hy, if_pos hlt]
    · refine ⟨{y | profW c (uZ_fn y) < y.val 3}, isOpen_lt hc_rhs (pC 3), hgt, ?_⟩
      intro y hy _; change profW c (uZ_fn y) < y.val 3 at hy
      change pot c (.zChart k) y = pot c (.zChart k) P
      dsimp only [pot, uZ_fn] at hy hgt ⊢
      rw [if_neg (not_lt_of_gt hy), if_neg (not_lt_of_gt hgt)]
  | wIn j =>
    change P.val ∉ SigmaSet c at hext
    rcases hi with ⟨hlo, hhi, hxy, _⟩
    obtain ⟨_, _, _, huW, hw_eq, _, hρ_eq⟩ :=
      wWindow_props hM c j (W := P.val 3) (by linarith) (by linarith)
    let sW_fn : Comp c → ℝ := fun y => sW c j (y.val 3)
    have hZ_ne : P.val 2 ≠ zS c (sW_fn P) := fun hZ_P => by
      apply hext ((mem_SigmaSet_iff hM c P.val).mpr ⟨uOfS M (sW_fn P), huW, ?_, ?_, ?_⟩)
      · unfold profZ; rw [sOfU_uOfS]; exact hZ_P
      · unfold profW; rw [sOfU_uOfS]; exact hw_eq.symm
      · unfold profX; rw [sOfU_uOfS, hρ_eq]; linarith
    have hprod_ne : sw c j * (P.val 2 - zS c (sW_fn P)) ≠ 0 :=
      mul_ne_zero (sw_ne_zero c j) (sub_ne_zero.mpr hZ_ne)
    have hc_fn : Continuous (fun y : Comp c => sw c j * (y.val 2 - zS c (sW_fn y))) := by
      have csW : Continuous sW_fn := continuous_const.add (continuous_const.add ((pC 3).div_const _))
      exact continuous_const.mul ((pC 2).sub ((zS_continuous c).comp csW))
    rcases lt_or_gt_of_ne hprod_ne with hlt | hgt
    · refine ⟨{y | sw c j * (y.val 2 - zS c (sW_fn y)) < 0}, isOpen_lt hc_fn continuous_const, hlt, ?_⟩
      intro y hy _; change sw c j * (y.val 2 - zS c (sW_fn y)) < 0 at hy
      dsimp only [pot, sW_fn] at hy hlt ⊢
      rw [if_neg (not_lt_of_gt hy), if_neg (not_lt_of_gt hlt)]
    · refine ⟨{y | 0 < sw c j * (y.val 2 - zS c (sW_fn y))}, isOpen_lt continuous_const hc_fn, hgt, ?_⟩
      intro y hy _; change 0 < sw c j * (y.val 2 - zS c (sW_fn y)) at hy
      dsimp only [pot, sW_fn] at hy hgt ⊢
      rw [if_pos hy, if_pos hgt]
  | wOut j =>
    change P.val ∉ SigmaSet c at hext
    rcases hi with ⟨hlo, hhi, hxy, _⟩
    obtain ⟨_, _, _, huW, hw_eq, _, hρ_eq⟩ :=
      wWindow_props hM c j (W := P.val 3) (by linarith) (by linarith)
    let sW_fn : Comp c → ℝ := fun y => sW c j (y.val 3)
    have hZ_ne : P.val 2 ≠ zS c (sW_fn P) := fun hZ_P => by
      apply hext ((mem_SigmaSet_iff hM c P.val).mpr ⟨uOfS M (sW_fn P), huW, ?_, ?_, ?_⟩)
      · unfold profZ; rw [sOfU_uOfS]; exact hZ_P
      · unfold profW; rw [sOfU_uOfS]; exact hw_eq.symm
      · unfold profX; rw [sOfU_uOfS, hρ_eq]; linarith
    have hprod_ne : sw c j * (P.val 2 - zS c (sW_fn P)) ≠ 0 :=
      mul_ne_zero (sw_ne_zero c j) (sub_ne_zero.mpr hZ_ne)
    have hc_fn : Continuous (fun y : Comp c => sw c j * (y.val 2 - zS c (sW_fn y))) := by
      have csW : Continuous sW_fn := continuous_const.add (continuous_const.add ((pC 3).div_const _))
      exact continuous_const.mul ((pC 2).sub ((zS_continuous c).comp csW))
    rcases lt_or_gt_of_ne hprod_ne with hlt | hgt
    · refine ⟨{y | sw c j * (y.val 2 - zS c (sW_fn y)) < 0}, isOpen_lt hc_fn continuous_const, hlt, ?_⟩
      intro y hy _; change sw c j * (y.val 2 - zS c (sW_fn y)) < 0 at hy
      dsimp only [pot, sW_fn] at hy hlt ⊢
      rw [if_neg (not_lt_of_gt hy), if_neg (not_lt_of_gt hlt)]
    · refine ⟨{y | 0 < sw c j * (y.val 2 - zS c (sW_fn y))}, isOpen_lt continuous_const hc_fn, hgt, ?_⟩
      intro y hy _; change 0 < sw c j * (y.val 2 - zS c (sW_fn y)) at hy
      dsimp only [pot, sW_fn] at hy hgt ⊢
      rw [if_pos hy, if_pos hgt]
  | cross j =>
    change P.val ∉ SigmaSet c at hext
    rcases hi with ⟨hW_lt, hxy_lt, hZ_lt⟩
    have hW_ne : P.val 3 ≠ 0 := fun hW0 => by
      let s_b := P.val 2 / hSlope M
      have hH_pos : 0 < hSlope M := by unfold hSlope; positivity
      have hj_pos : 1 ≤ ((j.val : ℝ) + 1) := by
        have : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
        linarith
      have hj_lt : 4 * ((j.val : ℝ) + 1) + 1 < hSlope M := by
        unfold hSlope
        have : ((j.val : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt j.isLt)
        linarith
      have hZ_b := abs_lt.mp hZ_lt
      have hsb_lo : 20 * (((c j).1.val : ℕ) : ℝ) + 2 < s_b := by
        dsimp only [s_b]; rw [lt_div_iff₀ hH_pos]; unfold zp at hZ_b; linarith
      have hsb_hi : s_b < 20 * (((c j).1.val : ℕ) : ℝ) + 3 := by
        dsimp only [s_b]; rw [div_lt_iff₀ hH_pos]; unfold zp at hZ_b; linarith
      have hv_le : (((c j).1.val : ℕ) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast (Nat.le_of_lt_succ (c j).1.isLt)
      have hSp : 0 < Smax M := by unfold Smax; positivity
      have hu_b : uOfS M s_b ∈ Set.Icc (-1 : ℝ) 1 := by
        unfold uOfS
        constructor
        · have : 0 ≤ 2 * s_b / Smax M := div_nonneg (by linarith) (le_of_lt hSp)
          linarith
        · have : 2 * s_b / Smax M ≤ 2 := (div_le_iff₀ hSp).mpr (by unfold Smax; linarith)
          linarith
      have hout_b : ∀ m : Fin M, tj m s_b ≤ 2 ∨ 18 ≤ tj m s_b := by
        intro m; unfold tj
        by_cases hlt : m.val < (c j).1.val
        · right
          have : ((m.val : ℝ) + 1) ≤ (((c j).1.val : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
          linarith
        · left
          have : (((c j).1.val : ℕ) : ℝ) ≤ (m.val : ℝ) := by exact_mod_cast (Nat.le_of_not_lt hlt)
          linarith
      apply hext ((mem_SigmaSet_iff hM c P.val).mpr ⟨uOfS M s_b, hu_b, ?_, ?_, ?_⟩)
      · unfold profZ; rw [sOfU_uOfS]; unfold zS
        rw [Finset.sum_eq_zero fun m _ => termZ_zero c m s_b
          ((hout_b m).imp (fun h => by linarith) (fun h => by linarith)), add_zero]
        dsimp only [s_b]; field_simp [ne_of_gt hH_pos]
      · rw [hW0]; unfold profW; rw [sOfU_uOfS]; symm
        exact Finset.sum_eq_zero fun m _ => termW_zero c m s_b
          ((hout_b m).imp (fun h => by linarith) (fun h => by linarith))
      · unfold profX; rw [sOfU_uOfS]
        have hx0 : xS M s_b = 0 := Finset.sum_eq_zero fun m _ => termX_zero m s_b (hout_b m)
        have hρ1 : cylRho M (uOfS M s_b) = 1 := by
          rw [rho_eq_rS_of_mid M hM (by rw [sOfU_uOfS]; linarith)
            (by rw [sOfU_uOfS]; unfold Smax; linarith), sOfU_uOfS]
          unfold rS
          rw [Finset.sum_eq_zero fun m _ => termRSub_zero m s_b (hout_b m), sub_zero]
        rw [hx0, sub_zero, hρ1]; linarith
    have hZ_ne : P.val 2 ≠ zp c j := fun hZ_zp => by
      have htW_abs : |tjW c j (P.val 3) - 10| < 1 / 5 := by
        unfold tjW
        rw [add_sub_cancel_left, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_sw, mul_one]
        linarith
      have htW_b := abs_lt.mp htW_abs
      obtain ⟨htj_eq, _, _, huW, hw_eq, _, hρ_eq⟩ :=
        wWindow_props hM c j (W := P.val 3) (by linarith) (by linarith)
      let s := sW c j (P.val 3)
      have hx0 : xS M s = 0 := by
        rw [xS_eq_termX j s (by linarith) (by linarith)]; unfold termX
        rw [bump_eq_zero_of_ge (by norm_num) (by linarith : (46/5 : ℝ) ≤ tj j s),
            bump_eq_zero_of_le (by norm_num) (by linarith : tj j s ≤ 54/5),
            bump_eq_zero_of_ge (by norm_num) (by linarith : (71/10 : ℝ) ≤ tj j s),
            bump_eq_zero_of_le (by norm_num) (by linarith : tj j s ≤ 129/10)]; ring
      have hz0 : zS c s = zp c j := by
        rw [zS_eq_single c j s (by linarith) (by linarith)]; unfold termZ
        rw [bump_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith)]; ring
      apply hext ((mem_SigmaSet_iff hM c P.val).mpr ⟨uOfS M s, huW, ?_, ?_, ?_⟩)
      · unfold profZ; rw [sOfU_uOfS, hz0]; exact hZ_zp
      · unfold profW; rw [sOfU_uOfS]; exact hw_eq.symm
      · unfold profX; rw [sOfU_uOfS, hx0, sub_zero, hρ_eq]; linarith
    let VZ : Set (Comp c) := if P.val 2 < zp c j then {y | y.val 2 < zp c j} else {y | zp c j < y.val 2}
    let VW : Set (Comp c) := if P.val 3 < 0 then {y | y.val 3 < 0} else {y | 0 < y.val 3}
    have hVZ_open : IsOpen VZ := by
      dsimp only [VZ]; split_ifs
      · exact isOpen_lt (pC 2) continuous_const
      · exact isOpen_lt continuous_const (pC 2)
    have hVW_open : IsOpen VW := by
      dsimp only [VW]; split_ifs
      · exact isOpen_lt (pC 3) continuous_const
      · exact isOpen_lt continuous_const (pC 3)
    have hPVZ : P ∈ VZ := by
      dsimp only [VZ]; split_ifs with h1
      · exact h1
      · exact lt_of_le_of_ne (le_of_not_gt h1) hZ_ne.symm
    have hPVW : P ∈ VW := by
      dsimp only [VW]; split_ifs with h1
      · exact h1
      · exact lt_of_le_of_ne (le_of_not_gt h1) hW_ne.symm
    refine ⟨VZ ∩ VW, hVZ_open.inter hVW_open, ⟨hPVZ, hPVW⟩, ?_⟩
    intro y ⟨hyZ, hyW⟩ _
    dsimp only [VZ, VW] at hyZ hyW
    dsimp only [pot]
    have hbf : (if y.val 3 < 0 then (1 : PresentedGroup (LinRels c)) else genG c (c j).1) =
        (if P.val 3 < 0 then 1 else genG c (c j).1) := by
      by_cases hP3 : P.val 3 < 0
      · rw [if_pos hP3] at hyW ⊢; exact if_pos hyW
      · rw [if_neg hP3] at hyW ⊢; exact if_neg (not_lt_of_gt hyW)
    have htf : (if (c j).2 then (if zp c j < y.val 2 then (1 : PresentedGroup (LinRels c)) else genG c j.castSucc)
                else (if y.val 2 < zp c j then 1 else genG c j.succ)) =
               (if (c j).2 then (if zp c j < P.val 2 then 1 else genG c j.castSucc)
                else (if P.val 2 < zp c j then 1 else genG c j.succ)) := by
      by_cases hP2 : P.val 2 < zp c j
      · rw [if_pos hP2] at hyZ
        change y.val 2 < zp c j at hyZ
        have hy2_not : ¬ (zp c j < y.val 2) := not_lt_of_gt hyZ
        have hP2_not : ¬ (zp c j < P.val 2) := not_lt_of_gt hP2
        cases (c j).2 <;> simp [hP2, hyZ, hP2_not, hy2_not]
      · rw [if_neg hP2] at hyZ
        change zp c j < y.val 2 at hyZ
        have hP2_gt : zp c j < P.val 2 := lt_of_le_of_ne (le_of_not_gt hP2) hZ_ne.symm
        have hy2_not : ¬ (y.val 2 < zp c j) := not_lt_of_gt hyZ
        cases (c j).2 <;> simp [hP2, hyZ, hP2_gt, hy2_not]
    rw [htf, hbf]

-- Pairwise interior chart disjointness and local constancy lemmas
lemma wCharts_disjoint {M : ℕ} (c : Fin M → Fin (M + 1) × Bool)
    {j₁ j₂ : Fin M} (hne : j₁ ≠ j₂) {P : E4}
    (ht1 : 143 / 20 < tjW c j₁ (P 3) ∧ tjW c j₁ (P 3) < 257 / 20)
    (hx1 : (P 0 - xS M (sW c j₁ (P 3))) ^ 2 + (P 1) ^ 2 < 1 / 100)
    (hz1 : |P 2 - zS c (sW c j₁ (P 3))| < 1 / 2)
    (ht2 : 143 / 20 < tjW c j₂ (P 3) ∧ tjW c j₂ (P 3) < 257 / 20)
    (hx2 : (P 0 - xS M (sW c j₂ (P 3))) ^ 2 + (P 1) ^ 2 < 1 / 100)
    (hz2 : |P 2 - zS c (sW c j₂ (P 3))| < 1 / 2) : False := by
  let s₁ := sW c j₁ (P 3)
  let s₂ := sW c j₂ (P 3)
  have htj1 : tj j₁ s₁ = tjW c j₁ (P 3) := by dsimp only [s₁]; unfold tj sW; ring
  have htj2 : tj j₂ s₂ = tjW c j₂ (P 3) := by dsimp only [s₂]; unfold tj sW; ring
  have habs1 : |tj j₁ s₁ - 10| = |P 3| / 10 := by
    rw [htj1]; unfold tjW
    rw [add_sub_cancel_left, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_sw, mul_one]
  have habs2 : |tj j₂ s₂ - 10| = |P 3| / 10 := by
    rw [htj2]; unfold tjW
    rw [add_sub_cancel_left, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_sw, mul_one]
  by_cases hmid : |P 3| / 10 ≤ 3 / 2
  · have hm1 := abs_le.mp (by linarith only [habs1, hmid] : |tj j₁ s₁ - 10| ≤ 3 / 2)
    have hm2 := abs_le.mp (by linarith only [habs2, hmid] : |tj j₂ s₂ - 10| ≤ 3 / 2)
    have hzs1 : zS c s₁ = zp c j₁ := by
      rw [zS_eq_single c j₁ s₁ (by linarith) (by linarith)]; unfold termZ
      rw [bump_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith)]; ring
    have hzs2 : zS c s₂ = zp c j₂ := by
      rw [zS_eq_single c j₂ s₂ (by linarith) (by linarith)]; unfold termZ
      rw [bump_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith)]; ring
    change |P 2 - zS c s₁| < 1 / 2 at hz1
    change |P 2 - zS c s₂| < 1 / 2 at hz2
    rw [hzs1] at hz1; rw [hzs2] at hz2
    have hsep := zp_sep c hne
    have htri : |zp c j₁ - zp c j₂| ≤ |P 2 - zp c j₁| + |P 2 - zp c j₂| := by
      rw [show zp c j₁ - zp c j₂ = -(P 2 - zp c j₁) + (P 2 - zp c j₂) by ring]
      exact le_trans (abs_add_le _ _) (by rw [abs_neg])
    linarith only [hz1, hz2, hsep, htri]
  · have hn1 : ¬ (17 / 2 ≤ tj j₁ s₁ ∧ tj j₁ s₁ ≤ 23 / 2) := fun h =>
      hmid (by rw [← habs1]; exact abs_le.mpr ⟨by linarith, by linarith⟩)
    have hn2 : ¬ (17 / 2 ≤ tj j₂ s₂ ∧ tj j₂ s₂ ≤ 23 / 2) := fun h =>
      hmid (by rw [← habs2]; exact abs_le.mpr ⟨by linarith, by linarith⟩)
    have hxb1 := outer_x_bounds j₁ (s := s₁) ⟨by linarith, by linarith⟩ hn1
    have hxb2 := outer_x_bounds j₂ (s := s₂) ⟨by linarith, by linarith⟩ hn2
    have hd1 : |P 0 - xS M s₁| < 1 / 10 := by
      have : (P 0 - xS M s₁) ^ 2 < (1 / 10 : ℝ) ^ 2 := by nlinarith [sq_nonneg (P 1)]
      simpa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)] using sq_lt_sq.mp this
    have hd2 : |P 0 - xS M s₂| < 1 / 10 := by
      have : (P 0 - xS M s₂) ^ 2 < (1 / 10 : ℝ) ^ 2 := by nlinarith [sq_nonneg (P 1)]
      simpa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)] using sq_lt_sq.mp this
    have hdx : |xS M s₁ - xS M s₂| < 1 / 5 := by
      have htri : |xS M s₁ - xS M s₂| ≤ |P 0 - xS M s₁| + |P 0 - xS M s₂| := by
        rw [show xS M s₁ - xS M s₂ = -(P 0 - xS M s₁) + (P 0 - xS M s₂) by ring]
        exact le_trans (abs_add_le _ _) (by rw [abs_neg])
      linarith
    have hdx_b := abs_lt.mp hdx
    rcases lt_or_gt_of_ne (fun h : j₁.val = j₂.val => hne (Fin.ext h)) with hlt | hgt
    · have : ((j₁.val : ℝ) + 1) ≤ (j₂.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
      linarith [hxb1.2, hxb2.1]
    · have : ((j₂.val : ℝ) + 1) ≤ (j₁.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt)
      linarith [hxb2.2, hxb1.1]

lemma cross_wChart_disjoint {M : ℕ} (c : Fin M → Fin (M + 1) × Bool)
    {j₁ j₂ : Fin M} (hne : j₁ ≠ j₂) {P : E4}
    (hc1 : P ∈ chartE4 c (.cross j₁))
    (hz2 : |P 2 - zS c (sW c j₂ (P 3))| < 1 / 2) : False := by
  rcases hc1 with ⟨hW, _, hZ1⟩
  let s₂ := sW c j₂ (P 3)
  have htj2 : |tj j₂ s₂ - 10| < 1 / 5 := by
    unfold tj; dsimp only [s₂]; unfold sW tjW
    rw [show 20 * (j₂.val : ℝ) + 2 + (10 + P 3 / (10 * sw c j₂)) - (20 * (j₂.val : ℝ) + 2) - 10 =
        P 3 / (10 * sw c j₂) by ring,
        abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_sw, mul_one]
    linarith
  have hm2 := abs_lt.mp htj2
  have hzs2 : zS c s₂ = zp c j₂ := by
    rw [zS_eq_single c j₂ s₂ (by linarith) (by linarith)]; unfold termZ
    rw [bump_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith)]; ring
  change |P 2 - zS c s₂| < 1 / 2 at hz2
  rw [hzs2] at hz2
  have hsep := zp_sep c hne
  have htri : |zp c j₁ - zp c j₂| ≤ |P 2 - zp c j₁| + |P 2 - zp c j₂| := by
    rw [show zp c j₁ - zp c j₂ = -(P 2 - zp c j₁) + (P 2 - zp c j₂) by ring]
    exact le_trans (abs_add_le _ _) (by rw [abs_neg])
  linarith only [hZ1, hz2, hsep, htri]

lemma zChart_cross_analysis {M : ℕ} (c : Fin M → Fin (M + 1) × Bool)
    (k : Fin (M + 1)) (j : Fin M) {P : Comp c}
    (hzk : P ∈ chartSet c (.zChart k)) (hcj : P ∈ chartSet c (.cross j)) :
    k = (c j).1 ∧ P.val 2 ≠ zp c j ∧ profW c (uOfS M (P.val 2 / hSlope M)) = 0 := by
  rcases hzk with ⟨hlo, hhi, _, _, hno⟩
  rcases hcj with ⟨_, hxy, hZ_lt⟩
  have hZ_ne : P.val 2 ≠ zp c j := (hno j).resolve_left (not_lt_of_gt hxy)
  have hH_pos : 0 < hSlope M := by unfold hSlope; positivity
  have hj_pos : 1 ≤ ((j.val : ℝ) + 1) := by
    have : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _; linarith
  have hj_lt : 4 * ((j.val : ℝ) + 1) + 1 < hSlope M := by
    unfold hSlope
    have : ((j.val : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt j.isLt)
    linarith
  have hZ_b := abs_lt.mp hZ_lt
  let sZ := P.val 2 / hSlope M
  have hsZ_lo : 20 * (((c j).1.val : ℕ) : ℝ) + 2 < sZ := by
    dsimp only [sZ]; rw [lt_div_iff₀ hH_pos]; unfold zp at hZ_b; linarith
  have hsZ_hi : sZ < 20 * (((c j).1.val : ℕ) : ℝ) + 3 := by
    dsimp only [sZ]; rw [div_lt_iff₀ hH_pos]; unfold zp at hZ_b; linarith
  have hk_eq : k = (c j).1 := by
    by_contra hne
    rcases lt_or_gt_of_ne (fun h : k.val = (c j).1.val => hne (Fin.ext h)) with hlt | hgt
    · have hkM : k.val ≠ M := by have := (c j).1.isLt; omega
      unfold zHi at hhi; rw [if_neg hkM] at hhi
      have : ((k.val : ℝ) + 1) ≤ (((c j).1.val : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
      change sZ < _ at hhi; linarith
    · have hk0 : k.val ≠ 0 := by omega
      unfold zLo at hlo; rw [if_neg hk0] at hlo
      have : (((c j).1.val : ℕ) : ℝ) ≤ (((k.val - 1 : ℕ) : ℝ)) := by
        exact_mod_cast (Nat.le_pred_of_lt hgt)
      change _ < sZ at hlo; linarith
  have hw0 : profW c (uOfS M sZ) = 0 := by
    unfold profW; rw [sOfU_uOfS]
    apply Finset.sum_eq_zero; intro m _
    apply termW_zero; unfold tj
    by_cases hlt : m.val < (c j).1.val
    · right
      have : ((m.val : ℝ) + 1) ≤ (((c j).1.val : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
      linarith
    · left
      have : (((c j).1.val : ℕ) : ℝ) ≤ (m.val : ℝ) := by exact_mod_cast (Nat.le_of_not_lt hlt)
      linarith
  exact ⟨hk_eq, hZ_ne, hw0⟩

lemma zChart_wChart_analysis {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool)
    (k : Fin (M + 1)) (j : Fin M) {P : Comp c}
    (hzk : P ∈ chartSet c (.zChart k))
    (htW : (143 / 20 < tjW c j (P.val 3) ∧ tjW c j (P.val 3) < 99 / 10) ∨
           (101 / 10 < tjW c j (P.val 3) ∧ tjW c j (P.val 3) < 257 / 20))
    (hxW : (P.val 0 - xS M (sW c j (P.val 3))) ^ 2 + (P.val 1) ^ 2 < 1 / 100)
    (hzW : |P.val 2 - zS c (sW c j (P.val 3))| < 1 / 2) :
    (tjW c j (P.val 3) < 99 / 10 → k = j.castSucc ∧ pot c (.zChart k) P = pot c (.wIn j) P) ∧
    (101 / 10 < tjW c j (P.val 3) → k = j.succ ∧ pot c (.zChart k) P = pot c (.wOut j) P) := by
  rcases hzk with ⟨hlo, hhi, hxZ, hwZ, _⟩
  let sZ := P.val 2 / hSlope M
  let uZ := uOfS M sZ
  let tW := tjW c j (P.val 3)
  let s := sW c j (P.val 3)
  have hH_pos : 0 < hSlope M := by unfold hSlope; positivity
  obtain ⟨_, _, _, htj_sZ, _⟩ := zChart_props hM c k hlo hhi
  have hwZ_eq : profW c uZ = wS c sZ := by unfold profW; rw [sOfU_uOfS]
  have hxZ_eq : profX M uZ = xS M sZ := by unfold profX; rw [sOfU_uOfS]
  have htW_range : 143 / 20 < tW ∧ tW < 257 / 20 := by
    rcases htW with h | h <;> exact ⟨by linarith, by linarith⟩
  have htW_gap : 1 / 10 < |tW - 10| := by
    rcases htW with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hW_eq : P.val 3 = (10 * sw c j) * (tW - 10) := by
    dsimp only [tW]; unfold tjW
    have hsw : sw c j ≠ 0 := sw_ne_zero c j
    field_simp [hsw]; ring
  have hP3_abs : |P.val 3| = 10 * |tW - 10| := by
    rw [hW_eq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_sw, mul_one]
  have hwZ_b := abs_lt.mp (by rw [hwZ_eq] at hwZ; exact hwZ : |P.val 3 - wS c sZ| < 1 / 2)
  have hwS_ne : wS c sZ ≠ 0 := by
    intro h0; rw [h0] at hwZ_b
    have : |P.val 3| < 1 / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  -- Rule out 17/2 <= tW <= 23/2 (where zS = zp c j forces sZ on Balloon (c j).1 where wS = 0)
  have htW_not_mid : ¬ (17 / 2 ≤ tW ∧ tW ≤ 23 / 2) := by
    rintro ⟨hm1, hm2⟩
    have htj_s : tj j s = tW := by dsimp only [s, tW]; unfold tj sW; ring
    have hzs : zS c s = zp c j := by
      rw [zS_eq_single c j s (by linarith) (by linarith)]; unfold termZ
      rw [htj_s, bump_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith)]; ring
    rw [hzs] at hzW
    have hj_pos : 1 ≤ ((j.val : ℝ) + 1) := by
      have : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _; linarith
    have hj_lt : 4 * ((j.val : ℝ) + 1) + 1 < hSlope M := by
      unfold hSlope
      have : ((j.val : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt j.isLt)
      linarith
    have hZ_b := abs_lt.mp hzW
    have hsZ_lo : 20 * (((c j).1.val : ℕ) : ℝ) + 2 < sZ := by
      dsimp only [sZ]; rw [lt_div_iff₀ hH_pos]; unfold zp at hZ_b; linarith
    have hsZ_hi : sZ < 20 * (((c j).1.val : ℕ) : ℝ) + 3 := by
      dsimp only [sZ]; rw [div_lt_iff₀ hH_pos]; unfold zp at hZ_b; linarith
    apply hwS_ne
    apply Finset.sum_eq_zero; intro m _; apply termW_zero; unfold tj
    by_cases hlt : m.val < (c j).1.val
    · right
      have : ((m.val : ℝ) + 1) ≤ (((c j).1.val : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
      linarith
    · left
      have : (((c j).1.val : ℕ) : ℝ) ≤ (m.val : ℝ) := by exact_mod_cast (Nat.le_of_not_lt hlt)
      linarith
  -- So tW < 17/2 or 23/2 < tW, giving xS M s = 8*(j+1) and |P 3| > 15!
  have htj_s : tj j s = tW := by dsimp only [s, tW]; unfold tj sW; ring
  have hxS_s : xS M s = 8 * ((j.val : ℝ) + 1) := by
    rw [xS_eq_termX j s (by linarith) (by linarith)]; unfold termX
    by_cases hlt : tW < 17 / 2
    · rw [htj_s,
          bump_eq_one (by norm_num) (by norm_num) (by linarith) (le_of_lt hlt),
          bump_eq_zero_of_le (by norm_num) (by linarith),
          bump_eq_zero_of_ge (by norm_num) (by linarith : (71/10 : ℝ) ≤ tW),
          bump_eq_zero_of_le (by norm_num) (by linarith)]; ring
    · have hgt : 23 / 2 < tW := lt_of_not_ge fun h2 => htW_not_mid ⟨le_of_not_gt hlt, h2⟩
      rw [htj_s,
          bump_eq_zero_of_ge (by norm_num) (by linarith),
          bump_eq_one (by norm_num) (by norm_num) (le_of_lt hgt) (by linarith),
          bump_eq_zero_of_ge (by norm_num) (by linarith),
          bump_eq_zero_of_le (by norm_num) (by linarith : tW ≤ 129/10)]; ring
  obtain ⟨m, hm4, hm16, _⟩ := wS_ne_zero_window c hwS_ne
  have hm_not_mid : ¬ (17 / 2 ≤ tj m sZ ∧ tj m sZ ≤ 23 / 2) := by
    rintro ⟨h1, h2⟩; rcases htj_sZ m with ha | hb <;> linarith
  have hxb_m := outer_x_bounds m ⟨hm4, hm16⟩ hm_not_mid
  have hm_nn : (0 : ℝ) ≤ (m.val : ℝ) := Nat.cast_nonneg _
  have hm_le : ((m.val : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt m.isLt)
  have hρ_uZ : cylRho M uZ = 1 / 10 := by
    rw [rho_eq_rS_of_mid M hM (by rw [sOfU_uOfS]; unfold tj at hm4; linarith)
      (by rw [sOfU_uOfS]; unfold tj at hm16; unfold Smax; linarith), sOfU_uOfS]
    rw [rS_eq_single m sZ (by linarith) (by linarith)]; unfold termRSub
    rw [bump_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith)]; norm_num
  have hd_s : |P.val 0 - 8 * ((j.val : ℝ) + 1)| < 1 / 10 := by
    rw [← hxS_s]
    have hnn : 0 ≤ (P.val 1) ^ 2 := sq_nonneg (P.val 1)
    have : (P.val 0 - xS M s) ^ 2 < (1 / 10 : ℝ) ^ 2 := by linarith only [hxW, hnn]
    simpa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)] using sq_lt_sq.mp this
  have hd_sZ : |P.val 0 - xS M sZ| < 1 / 10 := by
    rw [hxZ_eq, hρ_uZ] at hxZ
    have hnn : 0 ≤ (P.val 1) ^ 2 := sq_nonneg (P.val 1)
    have : (P.val 0 - xS M sZ) ^ 2 < (1 / 10 : ℝ) ^ 2 := by linarith only [hxZ, hnn]
    simpa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)] using sq_lt_sq.mp this
  have hdx : |xS M sZ - 8 * ((j.val : ℝ) + 1)| < 1 / 5 := by
    have htri : |xS M sZ - 8 * ((j.val : ℝ) + 1)| ≤
        |P.val 0 - xS M sZ| + |P.val 0 - 8 * ((j.val : ℝ) + 1)| := by
      rw [show xS M sZ - 8 * ((j.val : ℝ) + 1) = -(P.val 0 - xS M sZ) + (P.val 0 - 8 * ((j.val : ℝ) + 1)) by ring]
      exact le_trans (abs_add_le _ _) (by rw [abs_neg])
    linarith
  have hdx_b := abs_lt.mp hdx
  have hmj : m = j := by
    by_contra hne
    rcases lt_or_gt_of_ne (fun h : m.val = j.val => hne (Fin.ext h)) with hlt | hgt
    · have h1 : ((m.val : ℝ) + 1) ≤ (j.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
      linarith only [hxb_m.2, hdx_b.1, h1]
    · have h1 : ((j.val : ℝ) + 1) ≤ (m.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt)
      linarith only [hxb_m.1, hdx_b.2, h1]
  subst m
  -- Rule out [4, 6.6] and [13.4, 16] where xS M sZ = 8*(j+1) + 2, forcing tj j sZ in (6.6, 7.25) or (12.75, 13.4)!
  have htj_narrow : (33 / 5 < tj j sZ ∧ tj j sZ < 29 / 4) ∨ (51 / 4 < tj j sZ ∧ tj j sZ < 67 / 5) := by
    rcases htj_sZ j with hleft | hright
    · left; refine ⟨?_, hleft⟩
      by_contra hle; have hle' : tj j sZ ≤ 33 / 5 := le_of_not_gt hle
      have hx_plus2 : xS M sZ = 8 * ((j.val : ℝ) + 1) + 2 := by
        rw [xS_eq_termX j sZ (by linarith only [hm4]) (by linarith only [hm16])]; unfold termX
        rw [bump_eq_one (by norm_num) (by norm_num) (by linarith only [hm4]) (by linarith only [hle']),
            bump_eq_zero_of_le (by norm_num) (by linarith only [hle']),
            bump_eq_one (by norm_num) (by norm_num) (by linarith only [hm4]) hle',
            bump_eq_zero_of_le (by norm_num) (by linarith only [hle'])]; ring
      linarith only [hx_plus2, hdx_b.2]
    · right; refine ⟨hright, ?_⟩
      by_contra hge; have hge' : 67 / 5 ≤ tj j sZ := le_of_not_gt hge
      have hx_plus2 : xS M sZ = 8 * ((j.val : ℝ) + 1) + 2 := by
        rw [xS_eq_termX j sZ (by linarith only [hm4]) (by linarith only [hm16])]; unfold termX
        rw [bump_eq_zero_of_ge (by norm_num) (by linarith only [hge']),
            bump_eq_one (by norm_num) (by norm_num) (by linarith only [hge']) (by linarith only [hm16]),
            bump_eq_zero_of_ge (by norm_num) (by linarith only [hge']),
            bump_eq_one (by norm_num) (by norm_num) hge' (by linarith only [hm16])]; ring
      linarith only [hx_plus2, hdx_b.2]
  have hwS_lin : wS c sZ = (10 * sw c j) * (tj j sZ - 10) := by
    rw [wS_eq_termW c j sZ (by linarith only [hm4]) (by linarith only [hm16])]; unfold termW
    rcases htj_narrow with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rw [bump_eq_one (by norm_num) (by norm_num) (by linarith only [h1]) (by linarith only [h2]), mul_one]
  have hwS_abs : 55 / 2 < |wS c sZ| := by
    rw [hwS_lin, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_sw, mul_one]
    rcases htj_narrow with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_neg (by linarith only [h2])]; linarith only [h2]
    · rw [abs_of_pos (by linarith only [h1])]; linarith only [h1]
  have hP3_big : 27 < |P.val 3| := by
    have htri : |wS c sZ| ≤ |P.val 3| + |P.val 3 - wS c sZ| := by
      calc |wS c sZ| = |P.val 3 + -(P.val 3 - wS c sZ)| := by congr 1; ring
        _ ≤ |P.val 3| + |-(P.val 3 - wS c sZ)| := abs_add_le _ _
        _ = |P.val 3| + |P.val 3 - wS c sZ| := by rw [abs_neg]
    have hsub_lt : |P.val 3 - wS c sZ| < 1 / 2 := by rw [← hwZ_eq]; exact hwZ
    linarith only [hwS_abs, htri, hsub_lt]
  have htW_zlin : tW < 73 / 10 ∨ 127 / 10 < tW := by
    have h27 : 27 / 10 < |tW - 10| := by linarith only [hP3_big, hP3_abs]
    by_cases hlt : tW < 10
    · left; rw [abs_of_neg (by linarith only [hlt])] at h27; linarith only [h27]
    · right; rw [abs_of_nonneg (by linarith only [hlt])] at h27; linarith only [h27]
  have hzS_lin : zS c s = hSlope M * s := by
    rw [zS_eq_single c j s (by rw [htj_s]; linarith only [htW_range.1]) (by rw [htj_s]; linarith only [htW_range.2]),
        termZ_zero c j s (htW_zlin.imp (fun h => by rw [htj_s]; linarith only [h]) (fun h => by rw [htj_s]; linarith only [h])),
        add_zero]
  -- Algebraic equivalence of the two half-space conditions!
  have h_iff : (P.val 3 < profW c uZ) ↔ (0 < sw c j * (P.val 2 - zS c s)) := by
    rw [hwZ_eq, hwS_lin, hzS_lin]
    have hP2_eq : P.val 2 = hSlope M * sZ := by dsimp only [sZ]; field_simp [ne_of_gt hH_pos]
    have hdiff_s : sZ - s = tj j sZ - tW := by dsimp only [s]; unfold tj sW; ring
    rw [hP2_eq, hW_eq, show hSlope M * sZ - hSlope M * s = hSlope M * (sZ - s) by ring, hdiff_s]
    unfold sw
    split_ifs with hcj2
    · constructor <;> intro h
      · have hlt : tW < tj j sZ := by linarith only [h]
        nlinarith only [hlt, hH_pos]
      · have hlt : 0 < tj j sZ - tW := pos_of_mul_pos_right (by linarith only [h]) (le_of_lt hH_pos)
        linarith only [hlt]
    · constructor <;> intro h
      · have hlt : tj j sZ < tW := by linarith only [h]
        nlinarith only [hlt, hH_pos]
      · have hlt : 0 < tW - tj j sZ := pos_of_mul_pos_right (by linarith only [h]) (le_of_lt hH_pos)
        linarith only [hlt]
  constructor
  · intro ht_in
    change tW < 99 / 10 at ht_in
    have hbranch : 33 / 5 < tj j sZ ∧ tj j sZ < 29 / 4 := by
      rcases htj_narrow with hb | ⟨hb1, _⟩
      · exact hb
      · exfalso
        have hsq := sw_sq c j
        have h1 : sw c j * P.val 3 = 10 * (tW - 10) := by
          rw [hW_eq]
          calc sw c j * (10 * sw c j * (tW - 10)) = 10 * (sw c j * sw c j) * (tW - 10) := by ring
            _ = 10 * (tW - 10) := by rw [hsq]; ring
        have h2 : sw c j * wS c sZ = 10 * (tj j sZ - 10) := by
          rw [hwS_lin]
          calc sw c j * (10 * sw c j * (tj j sZ - 10)) = 10 * (sw c j * sw c j) * (tj j sZ - 10) := by ring
            _ = 10 * (tj j sZ - 10) := by rw [hsq]; ring
        have h3 : |10 * (tW - 10) - 10 * (tj j sZ - 10)| < 1 / 2 := by
          rw [← h1, ← h2, ← mul_sub, abs_mul, abs_sw, one_mul, ← hwZ_eq]; exact hwZ
        have h3b := abs_lt.mp h3
        linarith only [ht_in, hb1, h3b.1]
    have hk_eq : k = j.castSucc := by
      by_contra hne
      rcases lt_or_gt_of_ne (fun h : k.val = j.val => hne (Fin.ext h)) with hlt | hgt
      · have hkM : k.val ≠ M := by have := j.isLt; omega
        unfold zHi at hhi; rw [if_neg hkM] at hhi
        have hkj : ((k.val : ℝ) + 1) ≤ (j.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
        unfold tj at hbranch; dsimp only [sZ] at hbranch; linarith only [hhi, hbranch.1, hkj]
      · have hk0 : k.val ≠ 0 := by omega
        unfold zLo at hlo; rw [if_neg hk0] at hlo
        have hkj : (j.val : ℝ) ≤ (((k.val - 1 : ℕ) : ℝ)) := by exact_mod_cast (Nat.le_pred_of_lt hgt)
        unfold tj at hbranch; dsimp only [sZ] at hbranch; linarith only [hlo, hbranch.2, hkj]
    refine ⟨hk_eq, ?_⟩
    subst hk_eq
    dsimp only [pot]
    by_cases hc1 : P.val 3 < profW c uZ
    · have hc2 := h_iff.mp hc1
      dsimp only [uZ, sZ, s] at hc1 hc2
      rw [if_pos hc1, if_pos hc2]
    · have hc2 : ¬ (0 < sw c j * (P.val 2 - zS c s)) := fun h => hc1 (h_iff.mpr h)
      dsimp only [uZ, sZ, s] at hc1 hc2
      rw [if_neg hc1, if_neg hc2]
  · intro ht_out
    change 101 / 10 < tW at ht_out
    have hbranch : 51 / 4 < tj j sZ ∧ tj j sZ < 67 / 5 := by
      rcases htj_narrow with ⟨_, hb2⟩ | hb
      · exfalso
        have hsq := sw_sq c j
        have h1 : sw c j * P.val 3 = 10 * (tW - 10) := by
          rw [hW_eq]
          calc sw c j * (10 * sw c j * (tW - 10)) = 10 * (sw c j * sw c j) * (tW - 10) := by ring
            _ = 10 * (tW - 10) := by rw [hsq]; ring
        have h2 : sw c j * wS c sZ = 10 * (tj j sZ - 10) := by
          rw [hwS_lin]
          calc sw c j * (10 * sw c j * (tj j sZ - 10)) = 10 * (sw c j * sw c j) * (tj j sZ - 10) := by ring
            _ = 10 * (tj j sZ - 10) := by rw [hsq]; ring
        have h3 : |10 * (tW - 10) - 10 * (tj j sZ - 10)| < 1 / 2 := by
          rw [← h1, ← h2, ← mul_sub, abs_mul, abs_sw, one_mul, ← hwZ_eq]; exact hwZ
        have h3b := abs_lt.mp h3
        linarith only [ht_out, hb2, h3b.2]
      · exact hb
    have hk_eq : k = j.succ := by
      by_contra hne
      rcases lt_or_gt_of_ne (fun h : k.val = j.val + 1 => hne (Fin.ext h)) with hlt | hgt
      · have hkM : k.val ≠ M := by have := j.isLt; omega
        unfold zHi at hhi; rw [if_neg hkM] at hhi
        have hkj : (k.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast (Nat.le_of_lt_succ hlt)
        unfold tj at hbranch; dsimp only [sZ] at hbranch; linarith only [hhi, hbranch.1, hkj]
      · have hk0 : k.val ≠ 0 := by omega
        unfold zLo at hlo; rw [if_neg hk0] at hlo
        have hkj : ((j.val : ℝ) + 1) ≤ (((k.val - 1 : ℕ) : ℝ)) := by
          have : j.val + 1 ≤ k.val - 1 := Nat.le_pred_of_lt hgt
          exact_mod_cast this
        unfold tj at hbranch; dsimp only [sZ] at hbranch; linarith only [hlo, hbranch.2, hkj]
    refine ⟨hk_eq, ?_⟩
    subst hk_eq
    dsimp only [pot]
    by_cases hc1 : P.val 3 < profW c uZ
    · have hc2 := h_iff.mp hc1
      dsimp only [uZ, sZ, s] at hc1 hc2
      rw [if_pos hc1, if_pos hc2]
    · have hc2 : ¬ (0 < sw c j * (P.val 2 - zS c s)) := fun h => hc1 (h_iff.mpr h)
      dsimp only [uZ, sZ, s] at hc1 hc2
      rw [if_neg hc1, if_neg hc2]

lemma cross_wIn_cocycle_const {M : ℕ} (c : Fin M → Fin (M + 1) × Bool)
    (j : Fin M) {y : Comp c}
    (hcj : y ∈ chartSet c (.cross j)) (hwi : y ∈ chartSet c (.wIn j)) :
    cocycleG c (.cross j) (.wIn j) y = if (c j).2 then 1 else genG c (c j).1 := by
  rcases hcj with ⟨hW_lt, _, _⟩
  rcases hwi with ⟨ht_lo, ht_hi, _, _⟩
  let s := sW c j (y.val 3)
  have ht_abs : |tj j s - 10| < 1 / 5 := by
    unfold tj; dsimp only [s]; unfold sW tjW
    rw [show 20 * (j.val : ℝ) + 2 + (10 + y.val 3 / (10 * sw c j)) - (20 * (j.val : ℝ) + 2) - 10 =
        y.val 3 / (10 * sw c j) by ring,
        abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_sw, mul_one]
    linarith
  have hm := abs_lt.mp ht_abs
  have hzs : zS c s = zp c j := by
    rw [zS_eq_single c j s (by linarith) (by linarith)]; unfold termZ
    rw [bump_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith)]; ring
  unfold cocycleG; dsimp only [pot, s] at hzs ⊢; rw [hzs]
  cases hfl : (c j).2
  · have hsw_val : sw c j = -1 := by unfold sw; rw [hfl]; simp
    have hy3_pos : 0 < y.val 3 := by
      unfold tjW at ht_hi; rw [hsw_val] at ht_hi; norm_num at ht_hi; linarith
    have hy3_not_lt : ¬ (y.val 3 < 0) := not_lt_of_gt hy3_pos
    rw [hsw_val, if_neg hy3_not_lt]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hiff : (0 < (-1 : ℝ) * (y.val 2 - zp c j)) ↔ (y.val 2 < zp c j) := by
      constructor <;> intro h <;> linarith
    by_cases hz_lt : y.val 2 < zp c j
    · rw [if_pos hz_lt, if_pos (hiff.mpr hz_lt)]; simp
    · rw [if_neg hz_lt, if_neg (fun h => hz_lt (hiff.mp h))]
      rw [lin_rel_false c j hfl, mul_assoc, mul_inv_cancel, mul_one]
  · have hsw_val : sw c j = 1 := by unfold sw; rw [hfl]; simp
    have hy3_neg : y.val 3 < 0 := by
      unfold tjW at ht_hi; rw [hsw_val] at ht_hi; linarith
    rw [hsw_val, if_pos hy3_neg]
    simp only [↓reduceIte, mul_one, one_mul]
    have hiff : (0 < y.val 2 - zp c j) ↔ (zp c j < y.val 2) := sub_pos
    by_cases hz_gt : zp c j < y.val 2
    · rw [if_pos hz_gt, if_pos (hiff.mpr hz_gt), mul_inv_cancel]
    · rw [if_neg hz_gt, if_neg (fun h => hz_gt (hiff.mp h)), mul_inv_cancel]

lemma cross_wOut_cocycle_const {M : ℕ} (c : Fin M → Fin (M + 1) × Bool)
    (j : Fin M) {y : Comp c}
    (hcj : y ∈ chartSet c (.cross j)) (hwo : y ∈ chartSet c (.wOut j)) :
    cocycleG c (.cross j) (.wOut j) y = if (c j).2 then genG c (c j).1 else 1 := by
  rcases hcj with ⟨hW_lt, _, _⟩
  rcases hwo with ⟨ht_lo, _, _, _⟩
  let s := sW c j (y.val 3)
  have ht_abs : |tj j s - 10| < 1 / 5 := by
    unfold tj; dsimp only [s]; unfold sW tjW
    rw [show 20 * (j.val : ℝ) + 2 + (10 + y.val 3 / (10 * sw c j)) - (20 * (j.val : ℝ) + 2) - 10 =
        y.val 3 / (10 * sw c j) by ring,
        abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_sw, mul_one]
    linarith
  have hm := abs_lt.mp ht_abs
  have hzs : zS c s = zp c j := by
    rw [zS_eq_single c j s (by linarith) (by linarith)]; unfold termZ
    rw [bump_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith)]; ring
  unfold cocycleG; dsimp only [pot, s] at hzs ⊢; rw [hzs]
  cases hfl : (c j).2
  · have hsw_val : sw c j = -1 := by unfold sw; rw [hfl]; simp
    have hy3_neg : y.val 3 < 0 := by
      unfold tjW at ht_lo; rw [hsw_val] at ht_lo; norm_num at ht_lo; linarith
    rw [hsw_val, if_pos hy3_neg]
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
    have hiff : (0 < (-1 : ℝ) * (y.val 2 - zp c j)) ↔ (y.val 2 < zp c j) := by
      constructor <;> intro h <;> linarith
    by_cases hz_lt : y.val 2 < zp c j
    · rw [if_pos hz_lt, if_pos (hiff.mpr hz_lt), mul_inv_cancel]
    · rw [if_neg hz_lt, if_neg (fun h => hz_lt (hiff.mp h)), mul_inv_cancel]
  · have hsw_val : sw c j = 1 := by unfold sw; rw [hfl]; simp
    have hy3_pos : 0 < y.val 3 := by
      unfold tjW at ht_lo; rw [hsw_val] at ht_lo; linarith
    have hy3_not_lt : ¬ (y.val 3 < 0) := not_lt_of_gt hy3_pos
    rw [hsw_val, if_neg hy3_not_lt]
    simp only [↓reduceIte, one_mul]
    have hiff : (0 < y.val 2 - zp c j) ↔ (zp c j < y.val 2) := sub_pos
    by_cases hz_gt : zp c j < y.val 2
    · rw [if_pos hz_gt, if_pos (hiff.mpr hz_gt)]; simp
    · rw [if_neg hz_gt, if_neg (fun h => hz_gt (hiff.mp h))]
      rw [lin_rel_true c j hfl, mul_assoc, mul_inv_cancel, mul_one]

lemma cocycleG_inv {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (i₁ i₂ : Chart M) (y : Comp c) :
    cocycleG c i₂ i₁ y = (cocycleG c i₁ i₂ y)⁻¹ := by
  unfold cocycleG; rw [mul_inv_rev, inv_inv]

lemma cocycleG_locConst {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool)
    (i₁ i₂ : Chart M) (P : Comp c) (h1 : P ∈ chartSet c i₁) (h2 : P ∈ chartSet c i₂) :
    ∃ V, IsOpen V ∧ P ∈ V ∧ ∀ y ∈ V, y ∈ chartSet c i₁ → y ∈ chartSet c i₂ →
      cocycleG c i₁ i₂ y = cocycleG c i₁ i₂ P := by
  have symm_wrap {a b : Chart M}
      (h : P ∈ chartSet c b → P ∈ chartSet c a →
        ∃ V, IsOpen V ∧ P ∈ V ∧ ∀ y ∈ V, y ∈ chartSet c b → y ∈ chartSet c a →
          cocycleG c b a y = cocycleG c b a P)
      (ha : P ∈ chartSet c a) (hb : P ∈ chartSet c b) :
      ∃ V, IsOpen V ∧ P ∈ V ∧ ∀ y ∈ V, y ∈ chartSet c a → y ∈ chartSet c b →
        cocycleG c a b y = cocycleG c a b P := by
    obtain ⟨V, hVo, hPV, hV⟩ := h hb ha
    refine ⟨V, hVo, hPV, fun y hy hya hyb => ?_⟩
    rw [cocycleG_inv c b a y, cocycleG_inv c b a P, hV y hy hyb hya]
  have ext_left (b : Chart M) (hext : P ∈ chartSet c .ext) (hb : P ∈ chartSet c b) :
      ∃ V, IsOpen V ∧ P ∈ V ∧ ∀ y ∈ V, y ∈ chartSet c .ext → y ∈ chartSet c b →
        cocycleG c .ext b y = cocycleG c .ext b P := by
    obtain ⟨V, hVo, hPV, hV⟩ := ext_pot_locConst hM c b P hext hb
    refine ⟨V, hVo, hPV, fun y hy _ hyb => ?_⟩
    unfold cocycleG
    change 1 * (pot c b y)⁻¹ = 1 * (pot c b P)⁻¹
    rw [hV y hy hyb]
  have z_wIn_case (k : Fin (M + 1)) (j : Fin M)
      (hzk : P ∈ chartSet c (.zChart k)) (hwi : P ∈ chartSet c (.wIn j)) :
      ∃ V, IsOpen V ∧ P ∈ V ∧ ∀ y ∈ V, y ∈ chartSet c (.zChart k) → y ∈ chartSet c (.wIn j) →
        cocycleG c (.zChart k) (.wIn j) y = cocycleG c (.zChart k) (.wIn j) P := by
    refine ⟨Set.univ, isOpen_univ, trivial, fun y _ hy1 hy2 => ?_⟩
    have hPy := (zChart_wChart_analysis hM c k j hzk (Or.inl ⟨hwi.1, hwi.2.1⟩) hwi.2.2.1 hwi.2.2.2).1 hwi.2.1
    have hyy := (zChart_wChart_analysis hM c k j hy1 (Or.inl ⟨hy2.1, hy2.2.1⟩) hy2.2.2.1 hy2.2.2.2).1 hy2.2.1
    unfold cocycleG; rw [hyy.2, hPy.2, mul_inv_cancel, mul_inv_cancel]
  have z_wOut_case (k : Fin (M + 1)) (j : Fin M)
      (hzk : P ∈ chartSet c (.zChart k)) (hwo : P ∈ chartSet c (.wOut j)) :
      ∃ V, IsOpen V ∧ P ∈ V ∧ ∀ y ∈ V, y ∈ chartSet c (.zChart k) → y ∈ chartSet c (.wOut j) →
        cocycleG c (.zChart k) (.wOut j) y = cocycleG c (.zChart k) (.wOut j) P := by
    refine ⟨Set.univ, isOpen_univ, trivial, fun y _ hy1 hy2 => ?_⟩
    have hPy := (zChart_wChart_analysis hM c k j hzk (Or.inr ⟨hwo.1, hwo.2.1⟩) hwo.2.2.1 hwo.2.2.2).2 hwo.1
    have hyy := (zChart_wChart_analysis hM c k j hy1 (Or.inr ⟨hy2.1, hy2.2.1⟩) hy2.2.2.1 hy2.2.2.2).2 hy2.1
    unfold cocycleG; rw [hyy.2, hPy.2, mul_inv_cancel, mul_inv_cancel]
  have z_cross_case (k : Fin (M + 1)) (j : Fin M)
      (hzk : P ∈ chartSet c (.zChart k)) (hcj : P ∈ chartSet c (.cross j)) :
      ∃ V, IsOpen V ∧ P ∈ V ∧ ∀ y ∈ V, y ∈ chartSet c (.zChart k) → y ∈ chartSet c (.cross j) →
        cocycleG c (.zChart k) (.cross j) y = cocycleG c (.zChart k) (.cross j) P := by
    apply symm_wrap (fun hcj' hzk' => ?_) hzk hcj
    obtain ⟨hk_eq, hZ_ne, hwP⟩ := zChart_cross_analysis c k j hzk' hcj'
    subst hk_eq
    have pC2 : Continuous (fun y : Comp c => y.val 2) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 2).comp continuous_subtype_val
    have heval : ∀ y : Comp c, y ∈ chartSet c (.zChart (c j).1) → y ∈ chartSet c (.cross j) →
        cocycleG c (.cross j) (.zChart (c j).1) y =
          if (c j).2 then (if zp c j < y.val 2 then 1 else genG c j.castSucc)
          else (if y.val 2 < zp c j then 1 else genG c j.succ) := by
      intro y hyz hyc
      obtain ⟨_, _, hwy⟩ := zChart_cross_analysis c (c j).1 j hyz hyc
      unfold cocycleG; dsimp only [pot]; rw [hwy, mul_inv_cancel_right]
    rcases lt_or_gt_of_ne hZ_ne with hlt | hgt
    · refine ⟨{y | y.val 2 < zp c j}, isOpen_lt pC2 continuous_const, hlt, fun y hy hyc hyz => ?_⟩
      change y.val 2 < zp c j at hy
      rw [heval y hyz hyc, heval P hzk' hcj']
      have hn1 : ¬ (zp c j < y.val 2) := not_lt_of_gt hy
      have hn2 : ¬ (zp c j < P.val 2) := not_lt_of_gt hlt
      cases (c j).2 <;> simp [hy, hlt, hn1, hn2]
    · refine ⟨{y | zp c j < y.val 2}, isOpen_lt continuous_const pC2, hgt, fun y hy hyc hyz => ?_⟩
      change zp c j < y.val 2 at hy
      rw [heval y hyz hyc, heval P hzk' hcj']
      have hn1 : ¬ (y.val 2 < zp c j) := not_lt_of_gt hy
      have hn2 : ¬ (P.val 2 < zp c j) := not_lt_of_gt hgt
      cases (c j).2 <;> simp [hy, hgt, hn1, hn2]
  have cross_wIn_case (j₁ j₂ : Fin M)
      (hc1 : P ∈ chartSet c (.cross j₁)) (hw2 : P ∈ chartSet c (.wIn j₂)) :
      ∃ V, IsOpen V ∧ P ∈ V ∧ ∀ y ∈ V, y ∈ chartSet c (.cross j₁) → y ∈ chartSet c (.wIn j₂) →
        cocycleG c (.cross j₁) (.wIn j₂) y = cocycleG c (.cross j₁) (.wIn j₂) P := by
    by_cases hjeq : j₁ = j₂
    · subst hjeq
      refine ⟨Set.univ, isOpen_univ, trivial, fun y _ hy1 hy2 => ?_⟩
      rw [cross_wIn_cocycle_const c j₁ hy1 hy2, cross_wIn_cocycle_const c j₁ hc1 hw2]
    · exact (cross_wChart_disjoint c hjeq hc1 hw2.2.2.2).elim
  have cross_wOut_case (j₁ j₂ : Fin M)
      (hc1 : P ∈ chartSet c (.cross j₁)) (hw2 : P ∈ chartSet c (.wOut j₂)) :
      ∃ V, IsOpen V ∧ P ∈ V ∧ ∀ y ∈ V, y ∈ chartSet c (.cross j₁) → y ∈ chartSet c (.wOut j₂) →
        cocycleG c (.cross j₁) (.wOut j₂) y = cocycleG c (.cross j₁) (.wOut j₂) P := by
    by_cases hjeq : j₁ = j₂
    · subst hjeq
      refine ⟨Set.univ, isOpen_univ, trivial, fun y _ hy1 hy2 => ?_⟩
      rw [cross_wOut_cocycle_const c j₁ hy1 hy2, cross_wOut_cocycle_const c j₁ hc1 hw2]
    · exact (cross_wChart_disjoint c hjeq hc1 hw2.2.2.2).elim
  cases i₁ with
  | ext => exact ext_left i₂ h1 h2
  | zChart k₁ =>
    cases i₂ with
    | ext => exact symm_wrap (ext_left (.zChart k₁)) h1 h2
    | zChart k₂ =>
      by_cases hk : k₁ = k₂
      · subst hk; refine ⟨Set.univ, isOpen_univ, trivial, fun y _ _ _ => ?_⟩
        unfold cocycleG; rw [mul_inv_cancel, mul_inv_cancel]
      · exfalso
        rcases lt_or_gt_of_ne (fun h : k₁.val = k₂.val => hk (Fin.ext h)) with hlt | hgt
        · have hk1M : k₁.val ≠ M := by have := k₂.isLt; omega
          have hk20 : k₂.val ≠ 0 := by omega
          have hhi1 := h1.2.1; have hlo2 := h2.1
          unfold zHi at hhi1; rw [if_neg hk1M] at hhi1
          unfold zLo at hlo2; rw [if_neg hk20] at hlo2
          have : (k₁.val : ℝ) ≤ (((k₂.val - 1 : ℕ) : ℝ)) := by exact_mod_cast (Nat.le_pred_of_lt hlt)
          linarith
        · have hk2M : k₂.val ≠ M := by have := k₁.isLt; omega
          have hk10 : k₁.val ≠ 0 := by omega
          have hhi2 := h2.2.1; have hlo1 := h1.1
          unfold zHi at hhi2; rw [if_neg hk2M] at hhi2
          unfold zLo at hlo1; rw [if_neg hk10] at hlo1
          have : (k₂.val : ℝ) ≤ (((k₁.val - 1 : ℕ) : ℝ)) := by exact_mod_cast (Nat.le_pred_of_lt hgt)
          linarith
    | wIn j₂ => exact z_wIn_case k₁ j₂ h1 h2
    | wOut j₂ => exact z_wOut_case k₁ j₂ h1 h2
    | cross j₂ => exact z_cross_case k₁ j₂ h1 h2
  | wIn j₁ =>
    cases i₂ with
    | ext => exact symm_wrap (ext_left (.wIn j₁)) h1 h2
    | zChart k₂ => exact symm_wrap (z_wIn_case k₂ j₁) h1 h2
    | wIn j₂ =>
      by_cases hj : j₁ = j₂
      · subst hj; refine ⟨Set.univ, isOpen_univ, trivial, fun y _ _ _ => ?_⟩
        unfold cocycleG; rw [mul_inv_cancel, mul_inv_cancel]
      · exact (wCharts_disjoint c hj ⟨h1.1, by linarith [h1.2.1]⟩ h1.2.2.1 h1.2.2.2
          ⟨h2.1, by linarith [h2.2.1]⟩ h2.2.2.1 h2.2.2.2).elim
    | wOut j₂ =>
      by_cases hj : j₁ = j₂
      · subst hj; exfalso; linarith [h1.2.1, h2.1]
      · exact (wCharts_disjoint c hj ⟨h1.1, by linarith [h1.2.1]⟩ h1.2.2.1 h1.2.2.2
          ⟨by linarith [h2.1], h2.2.1⟩ h2.2.2.1 h2.2.2.2).elim
    | cross j₂ => exact symm_wrap (cross_wIn_case j₂ j₁) h1 h2
  | wOut j₁ =>
    cases i₂ with
    | ext => exact symm_wrap (ext_left (.wOut j₁)) h1 h2
    | zChart k₂ => exact symm_wrap (z_wOut_case k₂ j₁) h1 h2
    | wIn j₂ =>
      by_cases hj : j₁ = j₂
      · subst hj; exfalso; linarith [h1.1, h2.2.1]
      · exact (wCharts_disjoint c hj ⟨by linarith [h1.1], h1.2.1⟩ h1.2.2.1 h1.2.2.2
          ⟨h2.1, by linarith [h2.2.1]⟩ h2.2.2.1 h2.2.2.2).elim
    | wOut j₂ =>
      by_cases hj : j₁ = j₂
      · subst hj; refine ⟨Set.univ, isOpen_univ, trivial, fun y _ _ _ => ?_⟩
        unfold cocycleG; rw [mul_inv_cancel, mul_inv_cancel]
      · exact (wCharts_disjoint c hj ⟨by linarith [h1.1], h1.2.1⟩ h1.2.2.1 h1.2.2.2
          ⟨by linarith [h2.1], h2.2.1⟩ h2.2.2.1 h2.2.2.2).elim
    | cross j₂ => exact symm_wrap (cross_wOut_case j₂ j₁) h1 h2
  | cross j₁ =>
    cases i₂ with
    | ext => exact symm_wrap (ext_left (.cross j₁)) h1 h2
    | zChart k₂ => exact symm_wrap (z_cross_case k₂ j₁) h1 h2
    | wIn j₂ => exact cross_wIn_case j₁ j₂ h1 h2
    | wOut j₂ => exact cross_wOut_case j₁ j₂ h1 h2
    | cross j₂ =>
      by_cases hj : j₁ = j₂
      · subst hj; refine ⟨Set.univ, isOpen_univ, trivial, fun y _ _ _ => ?_⟩
        unfold cocycleG; rw [mul_inv_cancel, mul_inv_cancel]
      · exfalso
        have hsep := zp_sep c hj
        have htri : |zp c j₁ - zp c j₂| ≤ |P.val 2 - zp c j₁| + |P.val 2 - zp c j₂| := by
          rw [show zp c j₁ - zp c j₂ = -(P.val 2 - zp c j₁) + (P.val 2 - zp c j₂) by ring]
          exact le_trans (abs_add_le _ _) (by rw [abs_neg])
        linarith [h1.2.2, h2.2.2, hsep, htri]

-- Cech 1-cocycle monodromy construction
abbrev fwdProd {X ι G : Type} [TopologicalSpace X] [Group G] (g : ι → ι → X → G) (i₀ : ι)
    {x₀ : X} (γ : Path x₀ x₀) {m : ℕ}
    (t : Fin (m + 2) → unitInterval) (α : Fin (m + 1) → ι) : G :=
  g i₀ (α 0) x₀ *
    ((List.finRange m).map (fun k : Fin m =>
      g (α k.castSucc) (α k.succ) (γ (t k.succ.castSucc)))).prod *
    g (α (Fin.last m)) i₀ x₀

abbrev IsCechCocycle {X ι G : Type} [TopologicalSpace X] [Group G]
    (U : ι → Set X) (g : ι → ι → X → G) : Prop :=
  (∀ i, IsOpen (U i)) ∧
  (∀ x : X, ∃ i, x ∈ U i) ∧
  (∀ i j x, x ∈ U i → x ∈ U j →
    ∃ V, IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, y ∈ U i → y ∈ U j → g i j y = g i j x) ∧
  (∀ i x, x ∈ U i → g i i x = 1) ∧
  (∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → g i j x * g j k x = g i k x)

abbrev IsCoveredSubdivision {X ι : Type} [TopologicalSpace X]
    (U : ι → Set X) {x₀ : X} (γ : Path x₀ x₀) {m : ℕ}
    (t : Fin (m + 2) → unitInterval) (α : Fin (m + 1) → ι) : Prop :=
  t 0 = 0 ∧ t (Fin.last (m + 1)) = 1 ∧
  (∀ k : Fin (m + 1), t k.castSucc ≤ t k.succ) ∧
  (∀ k : Fin (m + 1), ∀ s : unitInterval, t k.castSucc ≤ s → s ≤ t k.succ → γ s ∈ U (α k))

section CechCover

variable {X ι G : Type} [TopologicalSpace X] [Group G]
variable (U : ι → Set X) (g : ι → ι → X → G)

private abbrev PreE (U : ι → Set X) (G : Type) := Σ i : ι, ↥(U i) × G

private def cechRel (a b : PreE U G) : Prop :=
  a.2.1.1 = b.2.1.1 ∧ b.2.2 = a.2.2 * g a.1 b.1 a.2.1.1

private lemma cechRel_equivalence (hcoc : IsCechCocycle U g) : Equivalence (cechRel U g) where
  refl a := ⟨rfl, by rw [hcoc.2.2.2.1 a.1 a.2.1.1 a.2.1.2, mul_one]⟩
  symm := by
    rintro ⟨i, ⟨x, hxi⟩, h₁⟩ ⟨j, ⟨y, hyj⟩, h₂⟩ ⟨hxy, hh⟩
    dsimp only [cechRel] at hxy hh ⊢
    subst hxy
    refine ⟨rfl, ?_⟩
    have hinv : g i j x * g j i x = 1 := by
      rw [hcoc.2.2.2.2 i j i x hxi hyj hxi, hcoc.2.2.2.1 i x hxi]
    rw [hh, mul_assoc, hinv, mul_one]
  trans := by
    rintro ⟨i, ⟨x, hxi⟩, h₁⟩ ⟨j, ⟨y, hyj⟩, h₂⟩ ⟨k, ⟨z, hzk⟩, h₃⟩ ⟨hxy, hh₁⟩ ⟨hyz, hh₂⟩
    dsimp only [cechRel] at hxy hyz hh₁ hh₂ ⊢
    subst hxy
    subst hyz
    refine ⟨rfl, ?_⟩
    rw [hh₂, hh₁, mul_assoc, hcoc.2.2.2.2 i j k x hxi hyj hzk]

private def cechSetoid (hcoc : IsCechCocycle U g) : Setoid (PreE U G) :=
  ⟨cechRel U g, cechRel_equivalence U g hcoc⟩

private def E (hcoc : IsCechCocycle U g) : Type :=
  Quotient (cechSetoid U g hcoc)

private def mkE (hcoc : IsCechCocycle U g) (i : ι) (x : ↥(U i)) (h : G) : E U g hcoc :=
  Quotient.mk (cechSetoid U g hcoc) ⟨i, x, h⟩

private lemma mkE_eq_iff (hcoc : IsCechCocycle U g)
    {i j : ι} {x : ↥(U i)} {y : ↥(U j)} {h₁ h₂ : G} :
    mkE U g hcoc i x h₁ = mkE U g hcoc j y h₂ ↔ x.1 = y.1 ∧ h₂ = h₁ * g i j x.1 :=
  Quotient.eq (r := cechSetoid U g hcoc)

private def proj (hcoc : IsCechCocycle U g) : E U g hcoc → X :=
  Quotient.lift (fun a => a.2.1.1) (fun _ _ h => h.1)

private def smulE (hcoc : IsCechCocycle U g) (a : G) : E U g hcoc → E U g hcoc :=
  Quotient.lift (fun p => mkE U g hcoc p.1 p.2.1 (a * p.2.2)) (by
    intro p₁ p₂ h
    exact (mkE_eq_iff U g hcoc).mpr ⟨h.1, by rw [h.2, mul_assoc]⟩)

private def mulActionE (hcoc : IsCechCocycle U g) : MulAction G (E U g hcoc) where
  smul := smulE U g hcoc
  one_smul e := by
    refine Quotient.inductionOn e fun p => ?_
    change mkE U g hcoc p.1 p.2.1 (1 * p.2.2) = mkE U g hcoc p.1 p.2.1 p.2.2
    rw [one_mul]
  mul_smul a b e := by
    refine Quotient.inductionOn e fun p => ?_
    change mkE U g hcoc p.1 p.2.1 (a * b * p.2.2) = mkE U g hcoc p.1 p.2.1 (a * (b * p.2.2))
    rw [mul_assoc]

private lemma proj_isQuotientCoveringMap (hcoc : IsCechCocycle U g) :
    letI : TopologicalSpace G := ⊥
    letI : TopologicalSpace (E U g hcoc) := instTopologicalSpaceQuotient
    letI : MulAction G (E U g hcoc) := mulActionE U g hcoc
    IsQuotientCoveringMap (proj U g hcoc) G := by
  letI : TopologicalSpace G := ⊥
  haveI : DiscreteTopology G := ⟨rfl⟩
  letI : TopologicalSpace (E U g hcoc) := instTopologicalSpaceQuotient
  letI : MulAction G (E U g hcoc) := mulActionE U g hcoc
  have hproj_cont : Continuous (proj U g hcoc) := by
    apply continuous_quot_lift
    exact continuous_sigma fun i => continuous_subtype_val.comp continuous_fst
  have hproj_surj : Function.Surjective (proj U g hcoc) := by
    intro x
    obtain ⟨i, hxi⟩ := hcoc.2.1 x
    exact ⟨mkE U g hcoc i ⟨x, hxi⟩ 1, rfl⟩
  have hqmap : Topology.IsQuotientMap (proj U g hcoc) := by
    refine ⟨⟨TopologicalSpace.ext_iff.mpr fun s =>
      ⟨fun hs => hs.preimage hproj_cont, fun hs => ?_⟩⟩, hproj_surj⟩
    change IsOpen (proj U g hcoc ⁻¹' s) at hs
    rw [isOpen_iff_forall_mem_open]
    intro x hxs
    obtain ⟨i, hxi⟩ := hcoc.2.1 x
    let sec : ↥(U i) → E U g hcoc := fun u => mkE U g hcoc i u 1
    have hsec_cont : Continuous sec :=
      continuous_quot_mk.comp (continuous_sigmaMk.comp (continuous_id.prodMk continuous_const))
    have hsub_open : IsOpen (sec ⁻¹' (proj U g hcoc ⁻¹' s)) := hs.preimage hsec_cont
    have hval_eq : Subtype.val '' (sec ⁻¹' (proj U g hcoc ⁻¹' s)) = s ∩ U i := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Subtype.exists]
      constructor
      · rintro ⟨z, hzi, hzs, rfl⟩; exact ⟨hzs, hzi⟩
      · rintro ⟨hys, hyi⟩; exact ⟨y, hyi, hys, rfl⟩
    have hinter_open : IsOpen (s ∩ U i) := by
      rw [← hval_eq]
      exact (hcoc.1 i).isOpenMap_subtype_val _ hsub_open
    exact ⟨s ∩ U i, Set.inter_subset_left, hinter_open, ⟨hxs, hxi⟩⟩
  have hsmul_cont : ContinuousConstSMul G (E U g hcoc) := by
    constructor; intro a; apply continuous_quot_lift
    exact continuous_sigma fun i =>
      continuous_quot_mk.comp (continuous_sigmaMk.comp
        (continuous_fst.prodMk (continuous_of_discreteTopology.comp continuous_snd)))
  refine
    { toIsQuotientMap := hqmap
      toContinuousConstSMul := hsmul_cont
      apply_eq_iff_mem_orbit := ?_
      disjoint := ?_ }
  · intro e₁ e₂
    refine Quotient.inductionOn₂ e₁ e₂ fun p₁ p₂ => ?_
    rcases p₁ with ⟨i, ⟨x, hxi⟩, h₁⟩
    rcases p₂ with ⟨j, ⟨y, hyj⟩, h₂⟩
    constructor
    · intro hxy; change x = y at hxy; subst hxy
      refine ⟨h₁ * (h₂ * g j i x)⁻¹, ?_⟩
      change mkE U g hcoc j ⟨x, hyj⟩ (h₁ * (h₂ * g j i x)⁻¹ * h₂) = mkE U g hcoc i ⟨x, hxi⟩ h₁
      rw [mkE_eq_iff]; refine ⟨rfl, ?_⟩; rw [mul_assoc, inv_mul_cancel_right]
    · rintro ⟨a, ha⟩; exact (congrArg (proj U g hcoc) ha).symm
  · intro e
    refine Quotient.inductionOn e fun p => ?_
    rcases p with ⟨i, ⟨x, hxi⟩, h⟩
    let S : Set (E U g hcoc) := {e' | ∃ u : ↥(U i), e' = mkE U g hcoc i u h}
    have hS_open : IsOpen S := by
      change IsOpen (Quotient.mk (cechSetoid U g hcoc) ⁻¹' S)
      rw [isOpen_sigma_iff]; intro j; rw [isOpen_iff_forall_mem_open]
      rintro ⟨⟨y, hyj⟩, h'⟩ ⟨⟨z, hzi⟩, heq⟩
      have hrel := (mkE_eq_iff U g hcoc).mp heq.symm
      dsimp only at hrel; rcases hrel with ⟨hzy, hh'⟩; subst hzy
      obtain ⟨V, hVopen, hyV, hVconst⟩ := hcoc.2.2.1 i j z hzi hyj
      let W : Set (↥(U j) × G) := (Subtype.val ⁻¹' (V ∩ U i)) ×ˢ {h'}
      refine ⟨W, ?_, ?_, ?_⟩
      · rintro ⟨⟨w, hwj⟩, hw'⟩ ⟨⟨hwV, hwi⟩, hw'eq⟩
        simp only [Set.mem_singleton_iff] at hw'eq
        refine ⟨⟨w, hwi⟩, ?_⟩; symm
        change mkE U g hcoc i ⟨w, hwi⟩ h = mkE U g hcoc j ⟨w, hwj⟩ hw'
        rw [mkE_eq_iff]; exact ⟨rfl, by rw [hw'eq, hh', hVconst w hwV hwi hwj]⟩
      · exact ((hVopen.inter (hcoc.1 i)).preimage continuous_subtype_val).prod (isOpen_discrete _)
      · exact ⟨⟨hyV, hzi⟩, rfl⟩
    refine ⟨S, hS_open.mem_nhds ⟨⟨x, hxi⟩, rfl⟩, ?_⟩
    rintro a ⟨e', ⟨e₁, ⟨u₁, rfl⟩, rfl⟩, ⟨u₂, heq⟩⟩
    have hrel := (mkE_eq_iff U g hcoc).mp heq
    dsimp only at hrel; rcases hrel with ⟨hu, hh⟩
    rw [hcoc.2.2.2.1 i u₁.1 u₁.2, mul_one] at hh
    have h1 : a * h = 1 * h := by rw [one_mul, ← hh]
    exact mul_right_cancel h1

private def pref (g : ι → ι → X → G) (i₀ : ι) {x₀ : X} (γ : Path x₀ x₀) {m : ℕ}
    (t : Fin (m + 2) → unitInterval) (α : Fin (m + 1) → ι) :
    (k : ℕ) → k ≤ m → G
  | 0, _ => g i₀ (α 0) x₀
  | k + 1, hk =>
      pref g i₀ γ t α k (Nat.le_of_succ_le hk) *
        g (α ⟨k, by omega⟩) (α ⟨k + 1, by omega⟩) (γ (t ⟨k + 1, by omega⟩))

private lemma pref_eq_list_prod (g : ι → ι → X → G) (i₀ : ι) {x₀ : X} (γ : Path x₀ x₀) {m : ℕ}
    (t : Fin (m + 2) → unitInterval) (α : Fin (m + 1) → ι) (k : ℕ) (hk : k ≤ m) :
    pref g i₀ γ t α k hk =
      g i₀ (α 0) x₀ *
        ((List.finRange k).map (fun j : Fin k =>
          g (α ⟨j.val, by omega⟩) (α ⟨j.val + 1, by omega⟩) (γ (t ⟨j.val + 1, by omega⟩)))).prod := by
  induction k with
  | zero => simp [pref]
  | succ k ih =>
    rw [pref, ih (Nat.le_of_succ_le hk), mul_assoc]; congr 1
    rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, List.map_map]; rfl

private lemma pref_last_mul (g : ι → ι → X → G) (i₀ : ι) {x₀ : X} (γ : Path x₀ x₀) {m : ℕ}
    (t : Fin (m + 2) → unitInterval) (α : Fin (m + 1) → ι) :
    pref g i₀ γ t α m le_rfl * g (α (Fin.last m)) i₀ x₀ = fwdProd g i₀ γ t α := by
  rw [pref_eq_list_prod, fwdProd]; rfl

private lemma exists_interval {m : ℕ} (t : Fin (m + 2) → unitInterval)
    (ht0 : t 0 = 0) (ht1 : t (Fin.last (m + 1)) = 1)
    (hmono : ∀ k : Fin (m + 1), t k.castSucc ≤ t k.succ) (s : unitInterval) :
    ∃ k : Fin (m + 1), t k.castSucc ≤ s ∧ s ≤ t k.succ := by
  by_cases hs0 : s = 0
  · subst hs0; refine ⟨0, by rw [Fin.castSucc_zero, ht0], ?_⟩
    have h := hmono 0; rw [Fin.castSucc_zero, ht0] at h; exact h
  · have haux' : ∀ n : ℕ, (hn : n ≤ m + 1) → s ≤ t ⟨n, by omega⟩ →
        ∃ k : Fin (m + 1), t k.castSucc ≤ s ∧ s ≤ t k.succ := by
      intro n; induction n with
      | zero =>
        intro _ hs; exfalso; apply hs0
        exact le_antisymm (by simpa [ht0] using hs) s.2.1
      | succ n ih =>
        intro hn hs
        by_cases hle : t ⟨n, by omega⟩ ≤ s
        · exact ⟨⟨n, by omega⟩, hle, hs⟩
        · exact ih (by omega) (le_of_lt (not_le.mp hle))
    have hlast : (⟨m + 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) := rfl
    exact haux' (m + 1) le_rfl (by rw [hlast, ht1]; exact s.2.2)

private lemma mono_fin {m : ℕ} (t : Fin (m + 2) → unitInterval)
    (hmono : ∀ k : Fin (m + 1), t k.castSucc ≤ t k.succ) :
    Monotone t := by
  intro a b hab
  have haux : ∀ d : ℕ, ∀ i : ℕ, (hi : i + d < m + 2) →
      t ⟨i, by omega⟩ ≤ t ⟨i + d, hi⟩ := by
    intro d; induction d with
    | zero => intro i _; exact le_rfl
    | succ d ih => intro i hi; exact le_trans (ih i (by omega)) (hmono ⟨i + d, by omega⟩)
  have hd : a.val + (b.val - a.val) = b.val := Nat.add_sub_of_le hab
  have h := haux (b.val - a.val) a.val (by omega)
  have hfb : (⟨a.val + (b.val - a.val), by omega⟩ : Fin (m + 2)) = b := Fin.ext hd
  rw [hfb] at h; exact h

private lemma mkE_step_agree (hcoc : IsCechCocycle U g) (i₀ : ι) {x₀ : X} (γ : Path x₀ x₀)
    {m : ℕ} (t : Fin (m + 2) → unitInterval) (α : Fin (m + 1) → ι)
    (hcov : IsCoveredSubdivision U γ t α)
    (k₁ k₂ : Fin (m + 1)) (s : unitInterval)
    (h1a : t k₁.castSucc ≤ s) (h1b : s ≤ t k₁.succ)
    (h2a : t k₂.castSucc ≤ s) (h2b : s ≤ t k₂.succ) :
    mkE U g hcoc (α k₁) ⟨γ s, hcov.2.2.2 k₁ s h1a h1b⟩ (pref g i₀ γ t α k₁.val (Nat.le_of_lt_succ k₁.isLt)) =
    mkE U g hcoc (α k₂) ⟨γ s, hcov.2.2.2 k₂ s h2a h2b⟩ (pref g i₀ γ t α k₂.val (Nat.le_of_lt_succ k₂.isLt)) := by
  have hmono := mono_fin t hcov.2.2.1
  suffices hle : ∀ (a b : Fin (m + 1)), a ≤ b →
      ∀ (ha1 : t a.castSucc ≤ s) (ha2 : s ≤ t a.succ) (hb1 : t b.castSucc ≤ s) (hb2 : s ≤ t b.succ),
      mkE U g hcoc (α a) ⟨γ s, hcov.2.2.2 a s ha1 ha2⟩ (pref g i₀ γ t α a.val (Nat.le_of_lt_succ a.isLt)) =
      mkE U g hcoc (α b) ⟨γ s, hcov.2.2.2 b s hb1 hb2⟩ (pref g i₀ γ t α b.val (Nat.le_of_lt_succ b.isLt)) by
    rcases le_total k₁ k₂ with h | h
    · exact hle k₁ k₂ h h1a h1b h2a h2b
    · exact (hle k₂ k₁ h h2a h2b h1a h1b).symm
  intro a b hab ha1 ha2 hb1 hb2
  have hstep : ∀ d : ℕ, (hd : a.val + d ≤ b.val) →
      mkE U g hcoc (α a) ⟨γ s, hcov.2.2.2 a s ha1 ha2⟩ (pref g i₀ γ t α a.val (Nat.le_of_lt_succ a.isLt)) =
      mkE U g hcoc (α ⟨a.val + d, by omega⟩)
        ⟨γ s, hcov.2.2.2 ⟨a.val + d, by omega⟩ s
          (le_trans (hmono (show (⟨a.val + d, by omega⟩ : Fin (m + 2)) ≤ b.castSucc from hd)) hb1)
          (le_trans ha2 (hmono (show a.succ ≤ (⟨a.val + d + 1, by omega⟩ : Fin (m + 2)) from by
            change a.val + 1 ≤ a.val + d + 1; omega)))⟩
        (pref g i₀ γ t α (a.val + d) (by omega)) := by
    intro d; induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd; rw [ih (by omega)]
      have hts : t ⟨a.val + d + 1, by omega⟩ = s := by
        apply le_antisymm
        · exact le_trans (hmono (show (⟨a.val + d + 1, by omega⟩ : Fin (m + 2)) ≤ b.castSucc from hd)) hb1
        · exact le_trans ha2 (hmono (show a.succ ≤ (⟨a.val + d + 1, by omega⟩ : Fin (m + 2)) from by
            change a.val + 1 ≤ a.val + d + 1; omega))
      rw [mkE_eq_iff]; refine ⟨rfl, ?_⟩
      change pref g i₀ γ t α (a.val + d + 1) (by omega) =
        pref g i₀ γ t α (a.val + d) (by omega) *
          g (α ⟨a.val + d, by omega⟩) (α ⟨a.val + d + 1, by omega⟩) (γ s)
      rw [pref, hts]
  have h := hstep (b.val - a.val) (by omega)
  have hadd : a.val + (b.val - a.val) = b.val := Nat.add_sub_of_le hab
  have hfb : (⟨a.val + (b.val - a.val), by omega⟩ : Fin (m + 1)) = b := Fin.ext hadd
  have hpref : pref g i₀ γ t α (a.val + (b.val - a.val)) (by omega) =
      pref g i₀ γ t α b.val (Nat.le_of_lt_succ b.isLt) := by
    have haux : ∀ k₁ k₂ (hk₁ : k₁ ≤ m) (hk₂ : k₂ ≤ m), k₁ = k₂ →
        pref g i₀ γ t α k₁ hk₁ = pref g i₀ γ t α k₂ hk₂ := by
      rintro k₁ _ hk₁ hk₂ rfl; rfl
    exact haux _ _ _ _ hadd
  rw [h, mkE_eq_iff]; refine ⟨rfl, ?_⟩; rw [hpref]
  have hdiag_b : g (α ⟨a.val + (b.val - a.val), by omega⟩) (α b) (γ s) = 1 := by
    rw [hfb]; exact hcoc.2.2.2.1 (α b) (γ s) (hcov.2.2.2 b s hb1 hb2)
  rw [hdiag_b, mul_one]

theorem cech_monodromy (x₀ : X) (i₀ : ι) (hx₀ : x₀ ∈ U i₀) (hcoc : IsCechCocycle U g) :
    ∃ ρ : FundamentalGroup X x₀ →* G,
      ∀ (γ : Path x₀ x₀) {m : ℕ} (t : Fin (m + 2) → unitInterval) (α : Fin (m + 1) → ι),
        IsCoveredSubdivision U γ t α →
        ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = (fwdProd g i₀ γ t α)⁻¹ := by
  letI : TopologicalSpace G := ⊥
  haveI : DiscreteTopology G := ⟨rfl⟩
  letI : TopologicalSpace (E U g hcoc) := instTopologicalSpaceQuotient
  letI : MulAction G (E U g hcoc) := mulActionE U g hcoc
  have hp : IsQuotientCoveringMap (proj U g hcoc) G := proj_isQuotientCoveringMap U g hcoc
  let e₀ : proj U g hcoc ⁻¹' {x₀} := ⟨mkE U g hcoc i₀ ⟨x₀, hx₀⟩ 1, rfl⟩
  let invOp : Gᵐᵒᵖ →* G :=
    { toFun := fun a => (MulOpposite.unop a)⁻¹
      map_one' := by simp
      map_mul' := fun a b => by simp [mul_inv_rev] }
  let ρ : FundamentalGroup X x₀ →* G := invOp.comp (hp.fundamentalGroupToMulOpposite e₀)
  refine ⟨ρ, ?_⟩
  intro γ m t α hcov
  change (MulOpposite.unop (hp.fundamentalGroupToMulOpposite e₀
    (FundamentalGroup.fromPath (Quotient.mk (Path.Homotopic.setoid x₀ x₀) γ))))⁻¹ =
    (fwdProd g i₀ γ t α)⁻¹
  congr 1
  rw [← MulOpposite.op_inj, MulOpposite.op_unop]
  rw [hp.fundamentalGroupToMulOpposite_apply_eq_Iff]
  have hex : ∀ s : unitInterval, ∃ k : Fin (m + 1), t k.castSucc ≤ s ∧ s ≤ t k.succ :=
    fun s => exists_interval t hcov.1 hcov.2.1 hcov.2.2.1 s
  let Γfun : unitInterval → E U g hcoc := fun s =>
    let k := (hex s).choose
    let hk := (hex s).choose_spec
    mkE U g hcoc (α k) ⟨γ s, hcov.2.2.2 k s hk.1 hk.2⟩
      (pref g i₀ γ t α k.val (Nat.le_of_lt_succ k.isLt))
  have hΓ_on : ∀ (k : Fin (m + 1)) (s : unitInterval) (h1 : t k.castSucc ≤ s) (h2 : s ≤ t k.succ),
      Γfun s = mkE U g hcoc (α k) ⟨γ s, hcov.2.2.2 k s h1 h2⟩
        (pref g i₀ γ t α k.val (Nat.le_of_lt_succ k.isLt)) := by
    intro k s h1 h2
    exact mkE_step_agree U g hcoc i₀ γ t α hcov (hex s).choose k s
      (hex s).choose_spec.1 (hex s).choose_spec.2 h1 h2
  have hΓ_cont : Continuous Γfun := by
    rw [continuous_iff_isClosed]; intro F hF
    let piece : Fin (m + 1) → Set unitInterval := fun k => Set.Icc (t k.castSucc) (t k.succ)
    have hcover : (Set.univ : Set unitInterval) = ⋃ k : Fin (m + 1), piece k := by
      ext s; simp only [Set.mem_univ, Set.mem_iUnion, piece, Set.mem_Icc, true_iff]; exact hex s
    have hpre : Γfun ⁻¹' F = ⋃ k : Fin (m + 1), (piece k ∩ Γfun ⁻¹' F) := by
      rw [← Set.iUnion_inter, ← hcover, Set.univ_inter]
    rw [hpre]; apply isClosed_iUnion_of_finite; intro k
    let loc : ↥(piece k) → E U g hcoc := fun s =>
      mkE U g hcoc (α k) ⟨γ s.1, hcov.2.2.2 k s.1 s.2.1 s.2.2⟩
        (pref g i₀ γ t α k.val (Nat.le_of_lt_succ k.isLt))
    have hloc_cont : Continuous loc := by
      have hsub : Continuous (fun s : ↥(piece k) =>
          (⟨γ s.1, hcov.2.2.2 k s.1 s.2.1 s.2.2⟩ : ↥(U (α k)))) :=
        (γ.continuous.comp continuous_subtype_val).subtype_mk _
      exact continuous_quot_mk.comp (continuous_sigmaMk.comp (hsub.prodMk continuous_const))
    have hpiece_closed : IsClosed (piece k) := isClosed_Icc
    have himg : piece k ∩ Γfun ⁻¹' F = Subtype.val '' (loc ⁻¹' F) := by
      ext s; constructor
      · rintro ⟨hs, hFs⟩; refine ⟨⟨s, hs⟩, ?_, rfl⟩
        change loc ⟨s, hs⟩ ∈ F; dsimp only [loc]; rw [← hΓ_on k s hs.1 hs.2]; exact hFs
      · rintro ⟨⟨s', hs'⟩, hFs', rfl⟩; refine ⟨hs', ?_⟩
        change Γfun s' ∈ F; rw [hΓ_on k s' hs'.1 hs'.2]; exact hFs'
    rw [himg]; exact hpiece_closed.isClosedMap_subtype_val _ (hF.preimage hloc_cont)
  have hΓ0 : Γfun 0 = e₀.1 := by
    have h0a : t (0 : Fin (m + 1)).castSucc ≤ 0 := by rw [Fin.castSucc_zero, hcov.1]
    have h0b : 0 ≤ t (0 : Fin (m + 1)).succ := by
      have h := hcov.2.2.1 0; rw [Fin.castSucc_zero, hcov.1] at h; exact h
    rw [hΓ_on 0 0 h0a h0b]
    change mkE U g hcoc (α 0) ⟨γ 0, _⟩ (g i₀ (α 0) x₀) = mkE U g hcoc i₀ ⟨x₀, hx₀⟩ 1
    symm; rw [mkE_eq_iff]; exact ⟨γ.source.symm, by rw [one_mul]⟩
  have hΓ1 : Γfun 1 = (fwdProd g i₀ γ t α) • e₀.1 := by
    have h1a : t (Fin.last m).castSucc ≤ 1 := (t _).2.2
    have h1b : 1 ≤ t (Fin.last m).succ := by
      have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
      rw [hlast, hcov.2.1]
    rw [hΓ_on (Fin.last m) 1 h1a h1b]
    change mkE U g hcoc (α (Fin.last m)) ⟨γ 1, _⟩ (pref g i₀ γ t α m le_rfl) =
      mkE U g hcoc i₀ ⟨x₀, hx₀⟩ (fwdProd g i₀ γ t α * 1)
    rw [mkE_eq_iff]; refine ⟨γ.target, ?_⟩
    have hγ1 : γ 1 = x₀ := γ.target
    dsimp only; rw [mul_one, hγ1, pref_last_mul]
  let Γ : Path e₀.1 ((fwdProd g i₀ γ t α) • e₀.1) := ⟨⟨Γfun, hΓ_cont⟩, hΓ0, hΓ1⟩
  let e₁ : proj U g hcoc ⁻¹' {x₀} :=
    ⟨(fwdProd g i₀ γ t α) • e₀.1, by
      change proj U g hcoc ((fwdProd g i₀ γ t α) • e₀.1) = x₀
      rw [hp.map_smul]; exact e₀.2⟩
  have hmap : (Path.Homotopic.Quotient.mk Γ).map ⟨proj U g hcoc, hp.continuous⟩ =
      (Path.Homotopic.Quotient.mk γ).cast e₀.2 e₁.2 := by
    change Path.Homotopic.Quotient.mk (Γ.map hp.continuous) =
      Path.Homotopic.Quotient.mk (γ.cast e₀.2 e₁.2)
    congr 1
  have hmono_eq := hp.isCoveringMap.monodromy_eq_of_map_eq
    (ex := e₀) (ey := e₁) (Γ := Path.Homotopic.Quotient.mk Γ) hmap
  exact (congrArg Subtype.val hmono_eq).symm

end CechCover

lemma chart_isCechCocycle {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool) :
    IsCechCocycle (chartSet c) (cocycleG c) := by
  refine ⟨chartSet_isOpen hM c, chartSet_covers hM c, cocycleG_locConst hM c, ?_, ?_⟩
  · intro i x _; unfold cocycleG; exact mul_inv_cancel _
  · intro i j k x _ _ _; unfold cocycleG; rw [mul_assoc, inv_mul_cancel_left]

-- 4D point & straight-segment / rectangular-loop helpers
def pt4 (x y z w : ℝ) : E4 := WithLp.toLp 2 ![x, y, z, w]

lemma pt4_0 (x y z w : ℝ) : pt4 x y z w 0 = x := rfl
lemma pt4_1 (x y z w : ℝ) : pt4 x y z w 1 = y := rfl
lemma pt4_2 (x y z w : ℝ) : pt4 x y z w 2 = z := rfl
lemma pt4_3 (x y z w : ℝ) : pt4 x y z w 3 = w := rfl

def segE4 (A B : E4) (t : ℝ) : E4 := (1 - t) • A + t • B

lemma segE4_apply (A B : E4) (t : ℝ) (i : Fin 4) :
    segE4 A B t i = (1 - t) * A i + t * B i := rfl

def x0Pt : E4 := pt4 0 2 0 0

def x0 {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool) : Comp c :=
  ⟨x0Pt, high_Y_not_mem_range hM c (by rw [x0Pt, pt4_1]; norm_num)⟩

lemma x0_mem_ext {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool) :
    x0 hM c ∈ chartSet c .ext :=
  high_Y_not_mem_Sigma hM c (by change x0Pt 1 > 1; rw [x0Pt, pt4_1]; norm_num)

def segPath {M : ℕ} {c : Fin M → Fin (M + 1) × Bool} (P Q : Comp c)
    (h : ∀ t : unitInterval, segE4 P.val Q.val t.1 ∉ Set.range (ribbonEmbed c)) :
    Path P Q where
  toFun t := ⟨segE4 P.val Q.val t.1, h t⟩
  continuous_toFun :=
    (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)).subtype_mk _
  source' := Subtype.ext (by ext i; simp [segE4_apply])
  target' := Subtype.ext (by ext i; simp [segE4_apply])

def topPt {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool) (X Z W : ℝ) : Comp c :=
  ⟨pt4 X 2 Z W, high_Y_not_mem_range hM c (by rw [pt4_1]; norm_num)⟩

def topSeg {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool) (X Z W : ℝ) :
    Path (x0 hM c) (topPt hM c X Z W) :=
  segPath (x0 hM c) (topPt hM c X Z W) fun t =>
    high_Y_not_mem_range hM c (by
      change 1 < segE4 x0Pt (pt4 X 2 Z W) t.1 1
      rw [segE4_apply, x0Pt, pt4_1, pt4_1]; linarith)

def mkArm {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool)
    (X₀ Y_low Z W : ℝ) (Q : Comp c) (hQ : Q.val = pt4 X₀ Y_low Z W)
    (hDrop : ∀ t : unitInterval, pt4 X₀ ((1 - t.1) * 2 + t.1 * Y_low) Z W ∉ Set.range (ribbonEmbed c)) :
    Path (x0 hM c) Q :=
  (topSeg hM c X₀ Z W).trans (segPath (topPt hM c X₀ Z W) Q fun t => by
    have heq : segE4 (topPt hM c X₀ Z W).val Q.val t.1 = pt4 X₀ ((1 - t.1) * 2 + t.1 * Y_low) Z W := by
      rw [hQ]; ext i; fin_cases i <;> simp [topPt, segE4_apply, pt4] <;> ring
    rw [heq]; exact hDrop t)

def mkRectLoop {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool)
    (X₀ Y_low Z₁ W₁ Z₂ W₂ : ℝ)
    (hDrop1 : ∀ t : unitInterval, pt4 X₀ ((1 - t.1) * 2 + t.1 * Y_low) Z₁ W₁ ∉ Set.range (ribbonEmbed c))
    (hBot : ∀ t : unitInterval,
      pt4 X₀ Y_low ((1 - t.1) * Z₁ + t.1 * Z₂) ((1 - t.1) * W₁ + t.1 * W₂) ∉ Set.range (ribbonEmbed c))
    (hDrop2 : ∀ t : unitInterval, pt4 X₀ ((1 - t.1) * 2 + t.1 * Y_low) Z₂ W₂ ∉ Set.range (ribbonEmbed c)) :
    Path (x0 hM c) (x0 hM c) :=
  let Q₁ : Comp c := ⟨pt4 X₀ Y_low Z₁ W₁, by simpa using hDrop1 1⟩
  let Q₂ : Comp c := ⟨pt4 X₀ Y_low Z₂ W₂, by simpa using hDrop2 1⟩
  let arm₁ := mkArm hM c X₀ Y_low Z₁ W₁ Q₁ rfl hDrop1
  let arm₂ := mkArm hM c X₀ Y_low Z₂ W₂ Q₂ rfl hDrop2
  let bot := segPath Q₁ Q₂ fun t => by
    have heq : segE4 Q₁.val Q₂.val t.1 =
        pt4 X₀ Y_low ((1 - t.1) * Z₁ + t.1 * Z₂) ((1 - t.1) * W₁ + t.1 * W₂) := by
      ext i; fin_cases i <;> simp [Q₁, Q₂, segE4_apply, pt4] <;> ring
    rw [heq]; exact hBot t
  arm₁.trans (bot.trans arm₂.symm)

-- Meridian loops at Z = zv M v := hSlope M * (20 * v + 3)
def zv (M : ℕ) (v : Fin (M + 1)) : ℝ := hSlope M * (20 * (v.val : ℝ) + 3)

lemma zv_ne_zp {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (v : Fin (M + 1)) (m : Fin M) :
    zv M v ≠ zp c m := by
  unfold zv zp
  have hH_pos : 0 < hSlope M := by unfold hSlope; positivity
  have hm_pos : 0 < 4 * ((m.val : ℝ) + 1) := by positivity
  have hm_lt : 4 * ((m.val : ℝ) + 1) < hSlope M := by
    unfold hSlope
    have : (m.val : ℝ) < (M : ℝ) := by exact_mod_cast m.isLt
    linarith
  by_cases hle : ((c m).1.val : ℕ) ≤ v.val
  · have h1 : (((c m).1.val : ℕ) : ℝ) ≤ (v.val : ℝ) := by exact_mod_cast hle
    intro heq; nlinarith
  · have h1 : (v.val : ℝ) + 1 ≤ (((c m).1.val : ℕ) : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt (lt_of_not_ge hle))
    intro heq; nlinarith

lemma zv_X0_sigma_eq {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool)
    (v : Fin (M + 1)) {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1)
    (hZ : zv M v = profZ c u) (hXY : (0 - profX M u) ^ 2 + 0 ≤ (cylRho M u) ^ 2 + 4) :
    (∀ m : Fin M, tj m (sOfU M u) ≤ 2 ∨ 18 ≤ tj m (sOfU M u)) ∧
      sOfU M u = 20 * (v.val : ℝ) + 3 := by
  let s := sOfU M u
  have hρ_le : cylRho M u ≤ 1 := le_trans (rho_le_rS M hu) (rS_bounds M s).2
  have hρ_nn : 0 ≤ cylRho M u := mul_nonneg (le_of_lt (profR_pos M hM u hu)) (Real.sqrt_nonneg _)
  have hno_zwin : ∀ m : Fin M, tj m s ≤ 73 / 10 ∨ 127 / 10 ≤ tj m s := by
    intro m; by_contra hnm
    have hm1 : 73 / 10 < tj m s := lt_of_not_ge fun h => hnm (Or.inl h)
    have hm2 : tj m s < 127 / 10 := lt_of_not_ge fun h => hnm (Or.inr h)
    by_cases hmid : 17 / 2 ≤ tj m s ∧ tj m s ≤ 23 / 2
    · have hzs : zS c s = zp c m := by
        rw [zS_eq_single c m s (by linarith) (by linarith)]; unfold termZ
        rw [bump_eq_one (by norm_num) (by norm_num) (by linarith [hmid.1]) (by linarith [hmid.2])]; ring
      exact zv_ne_zp c v m (by rw [hZ]; exact hzs)
    · have hxb := outer_x_bounds m ⟨by linarith, by linarith⟩ hmid
      have hm_nn : (0 : ℝ) ≤ (m.val : ℝ) := Nat.cast_nonneg _
      have hx_ge : 8 ≤ profX M u := by change 8 ≤ xS M s; linarith [hxb.1]
      nlinarith
  have hz_lin : profZ c u = hSlope M * s := by
    change zS c s = _; unfold zS
    rw [Finset.sum_eq_zero fun m _ => termZ_zero c m s (hno_zwin m), add_zero]
  have hH_ne : hSlope M ≠ 0 := ne_of_gt (by unfold hSlope; positivity)
  have hs_eq : s = 20 * (v.val : ℝ) + 3 :=
    mul_left_cancel₀ hH_ne (by rw [← hz_lin, ← hZ]; rfl)
  refine ⟨fun m => ?_, hs_eq⟩
  dsimp only [s] at hs_eq
  unfold tj; rw [hs_eq]
  by_cases hlt : m.val < v.val
  · right
    have : ((m.val : ℝ) + 1) ≤ (v.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
    linarith
  · left
    have : (v.val : ℝ) ≤ (m.val : ℝ) := by exact_mod_cast (Nat.le_of_not_lt hlt)
    linarith

lemma zv_X0_not_mem_Sigma {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool)
    (v : Fin (M + 1)) {P : E4} (hX : P 0 = 0) (hZ : P 2 = zv M v) (hW : P 3 ≠ 0) :
    P ∉ SigmaSet c := by
  rw [mem_SigmaSet_iff hM c P]
  rintro ⟨u, hu, hZu, hWu, hle⟩
  rw [hX] at hle
  obtain ⟨hout, _⟩ := zv_X0_sigma_eq hM c v hu (hZ.symm.trans hZu)
    (by nlinarith [sq_nonneg (P 1)])
  apply hW; rw [hWu]; change ∑ m : Fin M, termW c m (sOfU M u) = 0
  exact Finset.sum_eq_zero fun m _ => termW_zero c m _
    ((hout m).imp (fun h => by linarith) (fun h => by linarith))

lemma zv_X0_Y0_not_mem_range {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool)
    (v : Fin (M + 1)) {P : E4} (hX : P 0 = 0) (hY : P 1 = 0) (hZ : P 2 = zv M v) :
    P ∉ Set.range (ribbonEmbed c) := by
  intro hmem
  obtain ⟨u, hu, hZu, _, hReq⟩ := mem_range_ribbonEmbed_imp c hmem
  rw [hX, hY] at hReq
  obtain ⟨hout, hs_eq⟩ := zv_X0_sigma_eq hM c v hu (hZ.symm.trans hZu) (by linarith)
  have hv_nn : (0 : ℝ) ≤ (v.val : ℝ) := Nat.cast_nonneg _
  have hv_le : (v.val : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Nat.le_of_lt_succ v.isLt)
  have hx0 : profX M u = 0 := by
    change ∑ m : Fin M, termX m (sOfU M u) = 0
    exact Finset.sum_eq_zero fun m _ => termX_zero m _ (hout m)
  have hρ1 : cylRho M u = 1 := by
    rw [rho_eq_rS_of_mid M hM (by linarith) (by unfold Smax; linarith)]
    unfold rS
    rw [Finset.sum_eq_zero fun m _ => termRSub_zero m _ (hout m), sub_zero]
  rw [hx0, hρ1] at hReq; norm_num at hReq

lemma range_subset_Sigma {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) {P : E4}
    (hP : P ∈ Set.range (ribbonEmbed c)) : P ∈ SigmaSet c := by
  rcases hP with ⟨q, rfl⟩
  refine ⟨q.val, ?_, rfl⟩
  rw [Metric.mem_closedBall]
  exact le_of_eq q.property

def meridianLoop {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool) (v : Fin (M + 1)) :
    Path (x0 hM c) (x0 hM c) :=
  mkRectLoop hM c 0 0 (zv M v) (1 / 4) (zv M v) (-(1 / 4))
    (fun _ hmem => zv_X0_not_mem_Sigma hM c v rfl rfl (by rw [pt4_3]; norm_num) (range_subset_Sigma c hmem))
    (fun _ => zv_X0_Y0_not_mem_range hM c v rfl rfl (by rw [pt4_2]; ring))
    (fun _ hmem => zv_X0_not_mem_Sigma hM c v rfl rfl (by rw [pt4_3]; norm_num) (range_subset_Sigma c hmem))

lemma zv_bot_mem_zChart {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool)
    (v : Fin (M + 1)) {P : Comp c}
    (hX : P.val 0 = 0) (hY : P.val 1 = 0) (hZ : P.val 2 = zv M v) (hW : |P.val 3| ≤ 1 / 4) :
    P ∈ chartSet c (.zChart v) := by
  change P.val ∈ chartE4 c (.zChart v); dsimp only [chartE4]
  have hH_pos : 0 < hSlope M := by unfold hSlope; positivity
  have hsZ : P.val 2 / hSlope M = 20 * (v.val : ℝ) + 3 := by
    rw [hZ]; unfold zv; exact mul_div_cancel_left₀ _ (ne_of_gt hH_pos)
  rw [Set.mem_setOf_eq, hsZ]
  have hv_nn : (0 : ℝ) ≤ (v.val : ℝ) := Nat.cast_nonneg _
  have hv_le : (v.val : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Nat.le_of_lt_succ v.isLt)
  let uZ := uOfS M (20 * (v.val : ℝ) + 3)
  have hout : ∀ m : Fin M, tj m (20 * (v.val : ℝ) + 3) ≤ 2 ∨ 18 ≤ tj m (20 * (v.val : ℝ) + 3) := by
    intro m; unfold tj
    by_cases hlt : m.val < v.val
    · right; have : ((m.val : ℝ) + 1) ≤ (v.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
      linarith
    · left; have : (v.val : ℝ) ≤ (m.val : ℝ) := by exact_mod_cast (Nat.le_of_not_lt hlt)
      linarith
  have hx0 : profX M uZ = 0 := by
    unfold profX; rw [sOfU_uOfS]; exact Finset.sum_eq_zero fun m _ => termX_zero m _ (hout m)
  have hw0 : profW c uZ = 0 := by
    unfold profW; rw [sOfU_uOfS]
    exact Finset.sum_eq_zero fun m _ => termW_zero c m _
      ((hout m).imp (fun h => by linarith) (fun h => by linarith))
  have hρ1 : cylRho M uZ = 1 := by
    rw [rho_eq_rS_of_mid M hM (by dsimp only [uZ]; rw [sOfU_uOfS]; linarith)
      (by dsimp only [uZ]; rw [sOfU_uOfS]; unfold Smax; linarith)]
    dsimp only [uZ]; rw [sOfU_uOfS]; unfold rS
    rw [Finset.sum_eq_zero fun m _ => termRSub_zero m _ (hout m), sub_zero]
  refine ⟨?_, ?_, ?_, ?_, fun j => Or.inr (by rw [hZ]; exact zv_ne_zp c v j)⟩
  · unfold zLo; split_ifs with hv0
    · linarith
    · have : (((v.val - 1 : ℕ) : ℝ) + 1) = (v.val : ℝ) := by exact_mod_cast (Nat.sub_add_cancel (Nat.pos_of_ne_zero hv0))
      linarith
  · unfold zHi; split_ifs with hvM
    · unfold Smax; rw [hvM]; linarith
    · linarith
  · change (P.val 0 - profX M uZ) ^ 2 + (P.val 1) ^ 2 < (cylRho M uZ) ^ 2
    rw [hX, hY, hx0, hρ1]; norm_num
  · change |P.val 3 - profW c uZ| < 1 / 2
    rw [hw0, sub_zero]; linarith

lemma mkArm_zv_mem_ext {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool)
    (v : Fin (M + 1)) (W : ℝ) (hW : W ≠ 0) {Q : Comp c} (hQ : Q.val = pt4 0 0 (zv M v) W)
    {hDrop : ∀ t : unitInterval, pt4 0 ((1 - t.1) * 2 + t.1 * 0) (zv M v) W ∉ Set.range (ribbonEmbed c)}
    (r : unitInterval) :
    mkArm hM c 0 0 (zv M v) W Q hQ hDrop r ∈ chartSet c .ext := by
  change (mkArm hM c 0 0 (zv M v) W Q hQ hDrop r).val ∉ SigmaSet c
  unfold mkArm
  rw [Path.trans_apply]
  split_ifs
  · exact high_Y_not_mem_Sigma hM c (by
      unfold topSeg; change 1 < (segE4 x0Pt (pt4 0 2 (zv M v) W) _) 1
      rw [segE4_apply, x0Pt, pt4_1, pt4_1]; linarith)
  · change (segE4 (topPt hM c 0 (zv M v) W).val Q.val _) ∉ SigmaSet c
    rw [hQ]
    exact zv_X0_not_mem_Sigma hM c v
      (by rw [segE4_apply]; simp [topPt, pt4_0])
      (by rw [segE4_apply]; simp [topPt, pt4_2]; ring)
      (by
        rw [segE4_apply, show (topPt hM c 0 (zv M v) W).val 3 = W from rfl, pt4_3]
        have : (1 - (2 * r.1 - 1)) * W + (2 * r.1 - 1) * W = W := by ring
        rw [this]; exact hW)

theorem exists_retraction_rho {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool) :
    ∃ ρ : FundamentalGroup (Comp c) (x0 hM c) →* PresentedGroup (LinRels c),
      ∀ v : Fin (M + 1),
        ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (meridianLoop hM c v))) = genG c v := by
  obtain ⟨ρ, hρ⟩ := cech_monodromy (chartSet c) (cocycleG c) (x0 hM c) .ext
    (x0_mem_ext hM c) (chart_isCechCocycle hM c)
  refine ⟨ρ, fun v => ?_⟩
  let t0 : unitInterval := 0
  let t1 : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let t2 : unitInterval := ⟨3 / 4, by constructor <;> norm_num⟩
  let t3 : unitInterval := 1
  let t : Fin 4 → unitInterval := ![t0, t1, t2, t3]
  let α : Fin 3 → Chart M := ![.ext, .zChart v, .ext]
  have hcov : IsCoveredSubdivision (chartSet c) (meridianLoop hM c v) t α := by
    refine ⟨rfl, rfl, ?_, ?_⟩
    · intro k; fin_cases k
      · change (0 : ℝ) ≤ 1 / 2; norm_num
      · change (1 / 2 : ℝ) ≤ 3 / 4; norm_num
      · change (3 / 4 : ℝ) ≤ 1; norm_num
    · intro k s h1 h2
      fin_cases k
      · have h2' : s.1 ≤ 1 / 2 := h2
        change meridianLoop hM c v s ∈ chartSet c .ext
        unfold meridianLoop mkRectLoop
        rw [Path.trans_apply, dif_pos h2']
        exact mkArm_zv_mem_ext hM c v (1 / 4) (by norm_num) rfl _
      · have h1' : (1 / 2 : ℝ) ≤ s.1 := h1
        have h2' : s.1 ≤ 3 / 4 := h2
        change meridianLoop hM c v s ∈ chartSet c (.zChart v)
        by_cases hs12 : s.1 = 1 / 2
        · have hs_eq : s = t1 := Subtype.ext hs12
          rw [hs_eq]
          have hval : (meridianLoop hM c v t1).val = pt4 0 0 (zv M v) (1 / 4) := by
            unfold meridianLoop mkRectLoop
            rw [Path.trans_apply, dif_pos (le_refl (1 / 2 : ℝ))]
            have h21 : (⟨2 * (t1 : ℝ), by rw [show (t1 : ℝ) = 1 / 2 from rfl]; constructor <;> norm_num⟩ : unitInterval) = 1 :=
              Subtype.ext (by change 2 * (1 / 2 : ℝ) = 1; norm_num)
            rw [h21, Path.target]
          exact zv_bot_mem_zChart hM c v (by rw [hval, pt4_0]) (by rw [hval, pt4_1])
            (by rw [hval, pt4_2]) (by rw [hval, pt4_3]; norm_num)
        · have hgt : 1 / 2 < s.1 := lt_of_le_of_ne h1' (Ne.symm hs12)
          have hsub_le : 2 * s.1 - 1 ≤ 1 / 2 := by linarith only [h2']
          unfold meridianLoop mkRectLoop
          rw [Path.trans_apply, dif_neg (not_le_of_gt hgt), Path.trans_apply, dif_pos hsub_le]
          apply zv_bot_mem_zChart hM c v
          · change segE4 (pt4 0 0 (zv M v) (1 / 4)) (pt4 0 0 (zv M v) (-(1 / 4))) _ 0 = 0
            rw [segE4_apply, pt4_0, pt4_0]; ring
          · change segE4 (pt4 0 0 (zv M v) (1 / 4)) (pt4 0 0 (zv M v) (-(1 / 4))) _ 1 = 0
            rw [segE4_apply, pt4_1, pt4_1]; ring
          · change segE4 (pt4 0 0 (zv M v) (1 / 4)) (pt4 0 0 (zv M v) (-(1 / 4))) _ 2 = zv M v
            rw [segE4_apply, pt4_2, pt4_2]; ring
          · change |segE4 (pt4 0 0 (zv M v) (1 / 4)) (pt4 0 0 (zv M v) (-(1 / 4))) (2 * (2 * s.1 - 1)) 3| ≤ 1 / 4
            rw [segE4_apply, pt4_3, pt4_3]
            set τ : ℝ := 2 * (2 * s.1 - 1)
            have hτ0 : 0 ≤ τ := by dsimp only [τ]; linarith only [h1']
            have hτ1 : τ ≤ 1 := by dsimp only [τ]; linarith only [h2']
            exact abs_le.mpr ⟨by linarith only [hτ0, hτ1], by linarith only [hτ0, hτ1]⟩
      · have h1' : (3 / 4 : ℝ) ≤ s.1 := h1
        have h2' : s.1 ≤ 1 := h2
        change meridianLoop hM c v s ∈ chartSet c .ext
        have hnot12 : ¬ (s.1 ≤ 1 / 2) := by linarith only [h1']
        unfold meridianLoop mkRectLoop
        rw [Path.trans_apply, dif_neg hnot12, Path.trans_apply]
        by_cases hs34 : (⟨2 * s.1 - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨le_of_not_ge hnot12, h2'⟩⟩ : unitInterval).1 ≤ 1 / 2
        · rw [dif_pos hs34]
          have hs34' : 2 * s.1 - 1 ≤ 1 / 2 := hs34
          have h1_end : (⟨2 * (2 * s.1 - 1), by constructor <;> linarith only [h1', hs34']⟩ : unitInterval) = 1 :=
            Subtype.ext (by change 2 * (2 * s.1 - 1) = 1; linarith only [h1', hs34'])
          rw [h1_end, Path.target]
          exact zv_X0_not_mem_Sigma hM c v rfl rfl (by rw [pt4_3]; norm_num)
        · rw [dif_neg hs34, Path.symm_apply]
          exact mkArm_zv_mem_ext hM c v (-(1 / 4)) (by norm_num) rfl _
  rw [hρ (meridianLoop hM c v) t α hcov]
  -- Evaluate fwdProd on m = 2:
  have hγ_t1 : (meridianLoop hM c v t1).val = pt4 0 0 (zv M v) (1 / 4) := by
    unfold meridianLoop mkRectLoop
    rw [Path.trans_apply, dif_pos (le_refl (1 / 2 : ℝ))]
    have h21 : (⟨2 * (t1 : ℝ), by rw [show (t1 : ℝ) = 1 / 2 from rfl]; constructor <;> norm_num⟩ : unitInterval) = 1 :=
      Subtype.ext (by change 2 * (1 / 2 : ℝ) = 1; norm_num)
    rw [h21, Path.target]
  have hγ_t2 : (meridianLoop hM c v t2).val = pt4 0 0 (zv M v) (-(1 / 4)) := by
    unfold meridianLoop mkRectLoop
    rw [Path.trans_apply, dif_neg (by change ¬ ((3 / 4 : ℝ) ≤ 1 / 2); norm_num),
        Path.trans_apply, dif_pos (by change 2 * (3 / 4 : ℝ) - 1 ≤ 1 / 2; norm_num)]
    have h1_end : (⟨2 * (2 * (t2 : ℝ) - 1), by rw [show (t2 : ℝ) = 3 / 4 from rfl]; constructor <;> norm_num⟩ : unitInterval) = 1 :=
      Subtype.ext (by change 2 * (2 * (3 / 4 : ℝ) - 1) = 1; norm_num)
    rw [h1_end, Path.target]
  have hH_pos : 0 < hSlope M := by unfold hSlope; positivity
  have hw0 : profW c (uOfS M (zv M v / hSlope M)) = 0 := by
    rw [show zv M v / hSlope M = 20 * (v.val : ℝ) + 3 from by
      unfold zv; exact mul_div_cancel_left₀ _ (ne_of_gt hH_pos)]
    unfold profW; rw [sOfU_uOfS]
    apply Finset.sum_eq_zero; intro m _; apply termW_zero; unfold tj
    by_cases hlt : m.val < v.val
    · right; have : ((m.val : ℝ) + 1) ≤ (v.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
      linarith
    · left; have : (v.val : ℝ) ≤ (m.val : ℝ) := by exact_mod_cast (Nat.le_of_not_lt hlt)
      linarith
  have hpot1 : pot c (.zChart v) (meridianLoop hM c v t1) = genG c v := by
    dsimp only [pot]; rw [hγ_t1, pt4_2, pt4_3, hw0]
    rw [if_neg (by norm_num : ¬ ((1 / 4 : ℝ) < 0))]
  have hpot2 : pot c (.zChart v) (meridianLoop hM c v t2) = 1 := by
    dsimp only [pot]; rw [hγ_t2, pt4_2, pt4_3, hw0]
    rw [if_pos (by norm_num : (-(1 / 4) : ℝ) < 0)]
  have hc_ee : cocycleG c .ext .ext (x0 hM c) = 1 := mul_inv_cancel _
  have hc_01 : cocycleG c .ext (.zChart v) (meridianLoop hM c v t1) = (genG c v)⁻¹ := by
    unfold cocycleG; change 1 * (pot c (.zChart v) (meridianLoop hM c v t1))⁻¹ = _; rw [hpot1, one_mul]
  have hc_12 : cocycleG c (.zChart v) .ext (meridianLoop hM c v t2) = 1 := by
    unfold cocycleG; change pot c (.zChart v) (meridianLoop hM c v t2) * (1)⁻¹ = 1; rw [hpot2]; simp
  have hfin2 : List.finRange 2 = [(0 : Fin 2), (1 : Fin 2)] := rfl
  unfold fwdProd
  rw [hfin2]
  dsimp only [List.map, List.prod_cons, List.prod_nil, α, t, Fin.last,
    Fin.castSucc_zero, Fin.castSucc_mk, Fin.succ_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  change (cocycleG c .ext .ext (x0 hM c) *
    (cocycleG c .ext (.zChart v) (meridianLoop hM c v t1) *
      (cocycleG c (.zChart v) .ext (meridianLoop hM c v t2) * 1)) *
    cocycleG c .ext .ext (x0 hM c))⁻¹ = genG c v
  rw [hc_ee, hc_01, hc_12]
  group


-- Module B: Path homotopies, meridian slides, pivots, stacked-cube Wirtinger relation

lemma profX_nonneg (M : ℕ) (u : ℝ) : 0 ≤ profX M u := by
  unfold profX xS
  apply Finset.sum_nonneg; intro j _
  unfold termX
  have h1 := bump_nonneg 2 (7/2) (17/2) (46/5) (tj j (sOfU M u))
  have h2 := bump_nonneg (54/5) (23/2) (33/2) 18 (tj j (sOfU M u))
  have h3 := bump_nonneg (18/5) (39/10) (33/5) (71/10) (tj j (sOfU M u))
  have h4 := bump_nonneg (129/10) (67/5) (161/10) (82/5) (tj j (sOfU M u))
  have hj : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
  nlinarith only [h1, h2, h3, h4, hj]

lemma cylRho_pos_of_s {M : ℕ} (hM : 4 ≤ M) {s : ℝ} (hs0 : 0 < s) (hsS : s < Smax M) :
    0 < cylRho M (uOfS M s) := by
  have hSp : 0 < Smax M := by unfold Smax; positivity
  let u := uOfS M s
  have hu1 : -1 < u := by
    dsimp only [u]; unfold uOfS
    have : 0 < 2 * s / Smax M := div_pos (by linarith only [hs0]) hSp
    linarith
  have hu2 : u < 1 := by
    dsimp only [u]; unfold uOfS
    have : 2 * s / Smax M < 2 := (div_lt_iff₀ hSp).mpr (by linarith only [hsS])
    linarith
  unfold cylRho
  exact mul_pos (profR_pos M hM u ⟨le_of_lt hu1, le_of_lt hu2⟩)
    (Real.sqrt_pos.mpr (by nlinarith only [hu1, hu2]))

lemma balloon_interval_props {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool)
    (v : Fin (M + 1)) {s : ℝ}
    (hv1 : 20 * (v.val : ℝ) ≤ s) (hv2 : s ≤ 20 * (v.val : ℝ) + 4) (hs_lo : 3 / 2 ≤ s) :
    s ≤ Smax M - 3 / 2 ∧
      (∀ m : Fin M, tj m s ≤ 2 ∨ 18 ≤ tj m s) ∧
      xS M s = 0 ∧ zS c s = hSlope M * s ∧ wS c s = 0 ∧
      cylRho M (uOfS M s) = 1 := by
  have hv_le : (v.val : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Nat.le_of_lt_succ v.isLt)
  have hs_hi : s ≤ Smax M - 3 / 2 := by unfold Smax; linarith only [hv2, hv_le]
  have hout : ∀ m : Fin M, tj m s ≤ 2 ∨ 18 ≤ tj m s := by
    intro m; unfold tj
    by_cases hlt : m.val < v.val
    · right
      have hm : ((m.val : ℝ) + 1) ≤ (v.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
      linarith only [hv1, hm]
    · left
      have hm : (v.val : ℝ) ≤ (m.val : ℝ) := by exact_mod_cast (Nat.le_of_not_lt hlt)
      linarith only [hv2, hm]
  have hx : xS M s = 0 := Finset.sum_eq_zero fun m _ => termX_zero m s (hout m)
  have hz : zS c s = hSlope M * s := by
    unfold zS
    rw [Finset.sum_eq_zero fun m _ => termZ_zero c m s
      ((hout m).imp (fun h => by linarith) (fun h => by linarith)), add_zero]
  have hw : wS c s = 0 :=
    Finset.sum_eq_zero fun m _ => termW_zero c m s
      ((hout m).imp (fun h => by linarith) (fun h => by linarith))
  have hρ : cylRho M (uOfS M s) = 1 := by
    rw [rho_eq_rS_of_mid M hM (by rw [sOfU_uOfS]; exact hs_lo)
      (by rw [sOfU_uOfS]; exact hs_hi), sOfU_uOfS]
    unfold rS
    rw [Finset.sum_eq_zero fun m _ => termRSub_zero m s (hout m), sub_zero]
  exact ⟨hs_hi, hout, hx, hz, hw, hρ⟩

-- General homotopy primitives on Comp c
lemma homotopic_of_line {M : ℕ} {c : Fin M → Fin (M + 1) × Bool} {P Q : Comp c}
    (p q : Path P Q)
    (h : ∀ (τ s : unitInterval), segE4 (p s).val (q s).val τ.1 ∉ Set.range (ribbonEmbed c)) :
    p.Homotopic q := by
  refine ⟨{
    toFun := fun x => ⟨segE4 (p x.2).val (q x.2).val x.1.1, h x.1 x.2⟩
    continuous_toFun := by
      have hc1 : Continuous (fun x : unitInterval × unitInterval => (p x.2).val) :=
        continuous_subtype_val.comp (p.continuous.comp continuous_snd)
      have hc2 : Continuous (fun x : unitInterval × unitInterval => (q x.2).val) :=
        continuous_subtype_val.comp (q.continuous.comp continuous_snd)
      have hτ : Continuous (fun x : unitInterval × unitInterval => x.1.1) :=
        continuous_subtype_val.comp continuous_fst
      exact (((continuous_const.sub hτ).smul hc1).add (hτ.smul hc2)).subtype_mk _
    map_zero_left := fun s => Subtype.ext (by ext i; simp [segE4_apply])
    map_one_left := fun s => Subtype.ext (by ext i; simp [segE4_apply])
    prop' := fun τ s hs => by
      rcases hs with rfl | hs
      · simp only [Path.coe_toContinuousMap, Path.source]
        exact Subtype.ext (by ext i; simp [segE4_apply]; ring)
      · rw [Set.mem_singleton_iff] at hs; subst hs
        simp only [Path.coe_toContinuousMap, Path.target]
        exact Subtype.ext (by ext i; simp [segE4_apply]; ring) }⟩

def inBox (x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂ : ℝ) (P : E4) : Prop :=
  x₁ ≤ P 0 ∧ P 0 ≤ x₂ ∧ y₁ ≤ P 1 ∧ P 1 ≤ y₂ ∧ z₁ ≤ P 2 ∧ P 2 ≤ z₂ ∧ w₁ ≤ P 3 ∧ P 3 ≤ w₂

lemma inBox_pt4 {x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂ x y z w : ℝ}
    (hx1 : x₁ ≤ x) (hx2 : x ≤ x₂) (hy1 : y₁ ≤ y) (hy2 : y ≤ y₂)
    (hz1 : z₁ ≤ z) (hz2 : z ≤ z₂) (hw1 : w₁ ≤ w) (hw2 : w ≤ w₂) :
    inBox x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂ (pt4 x y z w) :=
  ⟨hx1, hx2, hy1, hy2, hz1, hz2, hw1, hw2⟩

lemma inBox_segE4 {x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂ : ℝ} {A B : E4}
    (hA : inBox x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂ A) (hB : inBox x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂ B)
    (t : unitInterval) : inBox x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂ (segE4 A B t.1) := by
  have ht0 : 0 ≤ t.1 := t.2.1
  have ht1 : t.1 ≤ 1 := t.2.2
  rcases hA with ⟨ax1, ax2, ay1, ay2, az1, az2, aw1, aw2⟩
  rcases hB with ⟨bx1, bx2, by1, by2, bz1, bz2, bw1, bw2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [segE4_apply]
  · nlinarith only [ht0, ht1, ax1, bx1]
  · nlinarith only [ht0, ht1, ax2, bx2]
  · nlinarith only [ht0, ht1, ay1, by1]
  · nlinarith only [ht0, ht1, ay2, by2]
  · nlinarith only [ht0, ht1, az1, bz1]
  · nlinarith only [ht0, ht1, az2, bz2]
  · nlinarith only [ht0, ht1, aw1, bw1]
  · nlinarith only [ht0, ht1, aw2, bw2]

lemma inBox_segPath {M : ℕ} {c : Fin M → Fin (M + 1) × Bool}
    {x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂ : ℝ} {P Q : Comp c}
    (h : ∀ t : unitInterval, segE4 P.val Q.val t.1 ∉ Set.range (ribbonEmbed c))
    (hP : inBox x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂ P.val) (hQ : inBox x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂ Q.val)
    (s : unitInterval) : inBox x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂ ((segPath P Q h) s).val :=
  inBox_segE4 hP hQ s

lemma inBox_trans {M : ℕ} {c : Fin M → Fin (M + 1) × Bool}
    {x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂ : ℝ} {P Q R : Comp c} (p : Path P Q) (q : Path Q R)
    (hp : ∀ s, inBox x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂ (p s).val)
    (hq : ∀ s, inBox x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂ (q s).val)
    (s : unitInterval) : inBox x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂ ((p.trans q) s).val := by
  rw [Path.trans_apply]; split_ifs
  · exact hp _
  · exact hq _

lemma inBox_symm {M : ℕ} {c : Fin M → Fin (M + 1) × Bool}
    {x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂ : ℝ} {P Q : Comp c} (p : Path P Q)
    (hp : ∀ s, inBox x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂ (p s).val)
    (s : unitInterval) : inBox x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂ (p.symm s).val := by
  rw [Path.symm_apply]; exact hp _

lemma homotopic_of_box {M : ℕ} {c : Fin M → Fin (M + 1) × Bool}
    {x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂ : ℝ} {P Q : Comp c} (p q : Path P Q)
    (hdisj : ∀ A : E4, inBox x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂ A → A ∉ Set.range (ribbonEmbed c))
    (hp : ∀ s, inBox x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂ (p s).val)
    (hq : ∀ s, inBox x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂ (q s).val) :
    p.Homotopic q :=
  homotopic_of_line p q fun τ s => hdisj _ (inBox_segE4 (hp s) (hq s) τ)

lemma quot_symm_trans {X : Type} [TopologicalSpace X] {a b d : X}
    (α : Path.Homotopic.Quotient a b) (β : Path.Homotopic.Quotient b d) :
    (α.trans β).symm = β.symm.trans α.symm := by
  calc (α.trans β).symm
      = ((β.symm.trans α.symm).trans (α.trans β)).trans (α.trans β).symm := by
          rw [← Path.Homotopic.Quotient.trans_assoc (β.symm.trans α.symm) α β,
              Path.Homotopic.Quotient.trans_assoc β.symm α.symm α,
              Path.Homotopic.Quotient.symm_trans,
              Path.Homotopic.Quotient.trans_refl,
              Path.Homotopic.Quotient.symm_trans,
              Path.Homotopic.Quotient.refl_trans]
    _ = β.symm.trans α.symm := by
          rw [Path.Homotopic.Quotient.trans_assoc,
              Path.Homotopic.Quotient.trans_symm,
              Path.Homotopic.Quotient.trans_refl]

lemma quot_symm_symm {X : Type} [TopologicalSpace X] {a b : X}
    (α : Path.Homotopic.Quotient a b) : α.symm.symm = α := by
  induction α using Path.Homotopic.Quotient.ind with | mk p =>
  change Path.Homotopic.Quotient.mk p.symm.symm = Path.Homotopic.Quotient.mk p
  rw [Path.symm_symm]

lemma segPath_symm_eq {M : ℕ} {c : Fin M → Fin (M + 1) × Bool} (P Q : Comp c)
    (h1 : ∀ t : unitInterval, segE4 P.val Q.val t.1 ∉ Set.range (ribbonEmbed c))
    (h2 : ∀ t : unitInterval, segE4 Q.val P.val t.1 ∉ Set.range (ribbonEmbed c)) :
    (segPath P Q h1).symm = segPath Q P h2 := by
  ext s i
  change segE4 P.val Q.val (1 - s.1) i = segE4 Q.val P.val s.1 i
  rw [segE4_apply, segE4_apply]; ring

lemma mkRectLoop_symm_quot {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool)
    (X₀ Y_low Z₁ W₁ Z₂ W₂ : ℝ)
    (hDrop1 : ∀ t : unitInterval, pt4 X₀ ((1 - t.1) * 2 + t.1 * Y_low) Z₁ W₁ ∉ Set.range (ribbonEmbed c))
    (hBot : ∀ t : unitInterval,
      pt4 X₀ Y_low ((1 - t.1) * Z₁ + t.1 * Z₂) ((1 - t.1) * W₁ + t.1 * W₂) ∉ Set.range (ribbonEmbed c))
    (hDrop2 : ∀ t : unitInterval, pt4 X₀ ((1 - t.1) * 2 + t.1 * Y_low) Z₂ W₂ ∉ Set.range (ribbonEmbed c))
    (hBotRev : ∀ t : unitInterval,
      pt4 X₀ Y_low ((1 - t.1) * Z₂ + t.1 * Z₁) ((1 - t.1) * W₂ + t.1 * W₁) ∉ Set.range (ribbonEmbed c)) :
    (Path.Homotopic.Quotient.mk (mkRectLoop hM c X₀ Y_low Z₁ W₁ Z₂ W₂ hDrop1 hBot hDrop2)).symm =
      Path.Homotopic.Quotient.mk (mkRectLoop hM c X₀ Y_low Z₂ W₂ Z₁ W₁ hDrop2 hBotRev hDrop1) := by
  unfold mkRectLoop
  dsimp only
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      quot_symm_trans, quot_symm_trans, quot_symm_symm, Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm,
      segPath_symm_eq _ _ _ _,
      ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]

-- Continuous 1-parameter family of mkRectLoop
lemma continuous_pt4_family {α : Type} [TopologicalSpace α]
    {fx fy fz fw : α → ℝ} (hx : Continuous fx) (hy : Continuous fy)
    (hz : Continuous fz) (hw : Continuous fw) :
    Continuous (fun a => pt4 (fx a) (fy a) (fz a) (fw a)) := by
  unfold pt4
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi; intro i; fin_cases i
  · exact hx
  · exact hy
  · exact hz
  · exact hw

lemma continuous_path_trans_family {M : ℕ} {c : Fin M → Fin (M + 1) × Bool}
    {p₀ p₁ p₂ : unitInterval → Comp c}
    (A : ∀ τ, Path (p₀ τ) (p₁ τ)) (B : ∀ τ, Path (p₁ τ) (p₂ τ))
    (hA : Continuous (fun x : unitInterval × unitInterval => (A x.1 x.2).val))
    (hB : Continuous (fun x : unitInterval × unitInterval => (B x.1 x.2).val)) :
    Continuous (fun x : unitInterval × unitInterval => ((A x.1).trans (B x.1) x.2).val) := by
  let cl : ℝ → unitInterval := Set.projIcc 0 1 zero_le_one
  have hcl : Continuous cl := continuous_projIcc
  let f₁ : unitInterval × unitInterval → E4 := fun x => (A x.1 (cl (2 * x.2.1))).val
  let f₂ : unitInterval × unitInterval → E4 := fun x => (B x.1 (cl (2 * x.2.1 - 1))).val
  have hf₁ : Continuous f₁ :=
    hA.comp (continuous_fst.prodMk (hcl.comp (continuous_const.mul (continuous_subtype_val.comp continuous_snd))))
  have hf₂ : Continuous f₂ :=
    hB.comp (continuous_fst.prodMk (hcl.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const)))
  have hstitch : Continuous (fun x : unitInterval × unitInterval =>
      if (x.2 : ℝ) ≤ 1 / 2 then f₁ x else f₂ x) := by
    refine continuous_if_le (continuous_subtype_val.comp continuous_snd) continuous_const
      hf₁.continuousOn hf₂.continuousOn ?_
    intro x hx
    change (A x.1 (cl (2 * (x.2 : ℝ)))).val = (B x.1 (cl (2 * (x.2 : ℝ) - 1))).val
    rw [hx]
    have hc1 : cl (2 * (1 / 2 : ℝ)) = 1 := by
      dsimp only [cl]; rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num]
      exact Set.projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩
    have hc0 : cl (2 * (1 / 2 : ℝ) - 1) = 0 := by
      dsimp only [cl]; rw [show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num]
      exact Set.projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩
    rw [hc1, hc0, Path.target, Path.source]
  refine hstitch.congr fun x => ?_
  rw [Path.trans_apply]
  split_ifs with hle
  · dsimp only [f₁, cl]
    have hmem : 2 * x.2.1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [x.2.2.1], by linarith [hle]⟩
    rw [Set.projIcc_of_mem zero_le_one hmem]
  · dsimp only [f₂, cl]
    have hmem : 2 * x.2.1 - 1 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [not_le.mp hle], by linarith [x.2.2.2]⟩
    rw [Set.projIcc_of_mem zero_le_one hmem]

lemma continuous_segPath_family {M : ℕ} {c : Fin M → Fin (M + 1) × Bool}
    (P Q : unitInterval → Comp c)
    (h : ∀ τ (t : unitInterval), segE4 (P τ).val (Q τ).val t.1 ∉ Set.range (ribbonEmbed c))
    (hP : Continuous (fun τ => (P τ).val)) (hQ : Continuous (fun τ => (Q τ).val)) :
    Continuous (fun x : unitInterval × unitInterval => (segPath (P x.1) (Q x.1) (h x.1) x.2).val) := by
  change Continuous (fun x : unitInterval × unitInterval =>
    (1 - x.2.1) • (P x.1).val + x.2.1 • (Q x.1).val)
  have hs : Continuous (fun x : unitInterval × unitInterval => x.2.1) :=
    continuous_subtype_val.comp continuous_snd
  exact ((continuous_const.sub hs).smul (hP.comp continuous_fst)).add
    (hs.smul (hQ.comp continuous_fst))

lemma continuous_mkArm_family {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool)
    (X₀ Y_low Z W : unitInterval → ℝ) (Q : unitInterval → Comp c)
    (hQ : ∀ τ, (Q τ).val = pt4 (X₀ τ) (Y_low τ) (Z τ) (W τ))
    (hDrop : ∀ τ (t : unitInterval),
      pt4 (X₀ τ) ((1 - t.1) * 2 + t.1 * Y_low τ) (Z τ) (W τ) ∉ Set.range (ribbonEmbed c))
    (cX : Continuous X₀) (cY : Continuous Y_low) (cZ : Continuous Z) (cW : Continuous W) :
    Continuous (fun x : unitInterval × unitInterval =>
      (mkArm hM c (X₀ x.1) (Y_low x.1) (Z x.1) (W x.1) (Q x.1) (hQ x.1) (hDrop x.1) x.2).val) := by
  have cT : Continuous (fun τ => (topPt hM c (X₀ τ) (Z τ) (W τ)).val) :=
    continuous_pt4_family cX continuous_const cZ cW
  have cQ : Continuous (fun τ => (Q τ).val) := by
    have heq : (fun τ => (Q τ).val) = fun τ => pt4 (X₀ τ) (Y_low τ) (Z τ) (W τ) := funext hQ
    rw [heq]; exact continuous_pt4_family cX cY cZ cW
  let hA : ∀ τ (t : unitInterval),
      segE4 (x0 hM c).val (topPt hM c (X₀ τ) (Z τ) (W τ)).val t.1 ∉ Set.range (ribbonEmbed c) :=
    fun τ t => high_Y_not_mem_range hM c (by
      change 1 < segE4 x0Pt (pt4 (X₀ τ) 2 (Z τ) (W τ)) t.1 1
      rw [segE4_apply, x0Pt, pt4_1, pt4_1]; linarith)
  let A : ∀ τ, Path (x0 hM c) (topPt hM c (X₀ τ) (Z τ) (W τ)) :=
    fun τ => segPath (x0 hM c) (topPt hM c (X₀ τ) (Z τ) (W τ)) (hA τ)
  let hB : ∀ τ (t : unitInterval),
      segE4 (topPt hM c (X₀ τ) (Z τ) (W τ)).val (Q τ).val t.1 ∉ Set.range (ribbonEmbed c) :=
    fun τ t => by
      have heq : segE4 (topPt hM c (X₀ τ) (Z τ) (W τ)).val (Q τ).val t.1 =
          pt4 (X₀ τ) ((1 - t.1) * 2 + t.1 * Y_low τ) (Z τ) (W τ) := by
        rw [hQ τ]; ext i; fin_cases i <;> simp [topPt, segE4_apply, pt4] <;> ring
      rw [heq]; exact hDrop τ t
  let B : ∀ τ, Path (topPt hM c (X₀ τ) (Z τ) (W τ)) (Q τ) :=
    fun τ => segPath (topPt hM c (X₀ τ) (Z τ) (W τ)) (Q τ) (hB τ)
  have cA : Continuous (fun x : unitInterval × unitInterval => (A x.1 x.2).val) :=
    continuous_segPath_family (fun _ => x0 hM c) (fun τ => topPt hM c (X₀ τ) (Z τ) (W τ)) hA
      continuous_const cT
  have cB : Continuous (fun x : unitInterval × unitInterval => (B x.1 x.2).val) :=
    continuous_segPath_family (fun τ => topPt hM c (X₀ τ) (Z τ) (W τ)) Q hB cT cQ
  exact continuous_path_trans_family A B cA cB

lemma mkRectLoop_homotopic {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool)
    (X₀ Y_low Z₁ W₁ Z₂ W₂ : unitInterval → ℝ)
    (cX : Continuous X₀) (cY : Continuous Y_low)
    (cZ₁ : Continuous Z₁) (cW₁ : Continuous W₁) (cZ₂ : Continuous Z₂) (cW₂ : Continuous W₂)
    (hDrop1 : ∀ τ (t : unitInterval),
      pt4 (X₀ τ) ((1 - t.1) * 2 + t.1 * Y_low τ) (Z₁ τ) (W₁ τ) ∉ Set.range (ribbonEmbed c))
    (hBot : ∀ τ (t : unitInterval),
      pt4 (X₀ τ) (Y_low τ) ((1 - t.1) * Z₁ τ + t.1 * Z₂ τ) ((1 - t.1) * W₁ τ + t.1 * W₂ τ) ∉
        Set.range (ribbonEmbed c))
    (hDrop2 : ∀ τ (t : unitInterval),
      pt4 (X₀ τ) ((1 - t.1) * 2 + t.1 * Y_low τ) (Z₂ τ) (W₂ τ) ∉ Set.range (ribbonEmbed c)) :
    (mkRectLoop hM c (X₀ 0) (Y_low 0) (Z₁ 0) (W₁ 0) (Z₂ 0) (W₂ 0)
      (hDrop1 0) (hBot 0) (hDrop2 0)).Homotopic
    (mkRectLoop hM c (X₀ 1) (Y_low 1) (Z₁ 1) (W₁ 1) (Z₂ 1) (W₂ 1)
      (hDrop1 1) (hBot 1) (hDrop2 1)) := by
  let L : ∀ τ : unitInterval, Path (x0 hM c) (x0 hM c) := fun τ =>
    mkRectLoop hM c (X₀ τ) (Y_low τ) (Z₁ τ) (W₁ τ) (Z₂ τ) (W₂ τ)
      (hDrop1 τ) (hBot τ) (hDrop2 τ)
  have hcont_val : Continuous (fun x : unitInterval × unitInterval => (L x.1 x.2).val) := by
    let Q₁ : unitInterval → Comp c := fun τ => ⟨pt4 (X₀ τ) (Y_low τ) (Z₁ τ) (W₁ τ), by simpa using hDrop1 τ 1⟩
    let Q₂ : unitInterval → Comp c := fun τ => ⟨pt4 (X₀ τ) (Y_low τ) (Z₂ τ) (W₂ τ), by simpa using hDrop2 τ 1⟩
    have cQ₁ : Continuous (fun τ => (Q₁ τ).val) := continuous_pt4_family cX cY cZ₁ cW₁
    have cQ₂ : Continuous (fun τ => (Q₂ τ).val) := continuous_pt4_family cX cY cZ₂ cW₂
    have cArm₁ := continuous_mkArm_family hM c X₀ Y_low Z₁ W₁ Q₁ (fun _ => rfl) hDrop1 cX cY cZ₁ cW₁
    have cArm₂ := continuous_mkArm_family hM c X₀ Y_low Z₂ W₂ Q₂ (fun _ => rfl) hDrop2 cX cY cZ₂ cW₂
    have cArm₂_symm : Continuous (fun x : unitInterval × unitInterval =>
        ((mkArm hM c (X₀ x.1) (Y_low x.1) (Z₂ x.1) (W₂ x.1) (Q₂ x.1) rfl (hDrop2 x.1)).symm x.2).val) :=
      cArm₂.comp (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd))
    let arm₁ : ∀ τ, Path (x0 hM c) (Q₁ τ) :=
      fun τ => mkArm hM c (X₀ τ) (Y_low τ) (Z₁ τ) (W₁ τ) (Q₁ τ) rfl (hDrop1 τ)
    let arm₂s : ∀ τ, Path (Q₂ τ) (x0 hM c) :=
      fun τ => (mkArm hM c (X₀ τ) (Y_low τ) (Z₂ τ) (W₂ τ) (Q₂ τ) rfl (hDrop2 τ)).symm
    let hBotSeg : ∀ τ (t : unitInterval),
        segE4 (Q₁ τ).val (Q₂ τ).val t.1 ∉ Set.range (ribbonEmbed c) :=
      fun τ t => by
        have heq : segE4 (Q₁ τ).val (Q₂ τ).val t.1 =
            pt4 (X₀ τ) (Y_low τ) ((1 - t.1) * Z₁ τ + t.1 * Z₂ τ)
              ((1 - t.1) * W₁ τ + t.1 * W₂ τ) := by
          ext i; fin_cases i <;> simp [Q₁, Q₂, segE4_apply, pt4] <;> ring
        rw [heq]; exact hBot τ t
    let bot : ∀ τ, Path (Q₁ τ) (Q₂ τ) := fun τ => segPath (Q₁ τ) (Q₂ τ) (hBotSeg τ)
    have cBot : Continuous (fun x : unitInterval × unitInterval => (bot x.1 x.2).val) :=
      continuous_segPath_family Q₁ Q₂ hBotSeg cQ₁ cQ₂
    have cTail : Continuous (fun x : unitInterval × unitInterval =>
        ((bot x.1).trans (arm₂s x.1) x.2).val) :=
      continuous_path_trans_family bot arm₂s cBot cArm₂_symm
    exact continuous_path_trans_family arm₁ (fun τ => (bot τ).trans (arm₂s τ)) cArm₁ cTail
  refine ⟨{
    toFun := fun x => L x.1 x.2
    continuous_toFun := hcont_val.subtype_mk _
    map_zero_left := fun _ => rfl
    map_one_left := fun _ => rfl
    prop' := fun τ s hs => by
      rcases hs with rfl | hs
      · exact (L τ).source.trans (L 0).source.symm
      · rw [Set.mem_singleton_iff] at hs; subst hs
        exact (L τ).target.trans (L 0).target.symm }⟩

-- Geometric disjointness lemmas for meridian slides, pivots, and stacked cube

-- 1. Balloon valid lemma: X <= 0 on s in [20*v, 20*v + 3], 3/2 <= s, avoiding all crossings
lemma balloon_nonposX_disjoint {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool)
    (v : Fin (M + 1)) {s : ℝ}
    (hv1 : 20 * (v.val : ℝ) ≤ s) (hv2 : s ≤ 20 * (v.val : ℝ) + 3) (hs_lo : 3 / 2 ≤ s)
    (h_avoid : ∀ m : Fin M, P 0 = -(1 / 2) ∨ hSlope M * s ≠ zp c m)
    (hX_le : P 0 ≤ 0) (hZ : P 2 = hSlope M * s)
    (hYW : P 3 ≠ 0 ∨ (P 0) ^ 2 + (P 1) ^ 2 < 1) :
    P ∉ Set.range (ribbonEmbed c) := by
  intro hmem
  obtain ⟨u, hu, hZu, hWu, hReq⟩ := mem_range_ribbonEmbed_imp c hmem
  let s' := sOfU M u
  have hρ_le : cylRho M u ≤ 1 := le_trans (rho_le_rS M hu) (rS_bounds M s').2
  have hρ_nn : 0 ≤ cylRho M u := mul_nonneg (le_of_lt (profR_pos M hM u hu)) (Real.sqrt_nonneg _)
  have hno_zwin : ∀ m : Fin M, tj m s' ≤ 73 / 10 ∨ 127 / 10 ≤ tj m s' := by
    intro m; by_contra hnm
    have hm1 : 73 / 10 < tj m s' := lt_of_not_ge fun h => hnm (Or.inl h)
    have hm2 : tj m s' < 127 / 10 := lt_of_not_ge fun h => hnm (Or.inr h)
    rcases h_avoid m with hXhalf | hne_zp
    · have hm_nn : (0 : ℝ) ≤ (m.val : ℝ) := Nat.cast_nonneg _
      have hm_le : ((m.val : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt m.isLt)
      have hρ10 : cylRho M u = 1 / 10 := by
        rw [rho_eq_rS_of_mid M hM (by dsimp only [s'] at hm1; unfold tj at hm1; linarith)
          (by dsimp only [s'] at hm2; unfold tj at hm2; unfold Smax; linarith)]
        change rS M s' = 1 / 10
        rw [rS_eq_single m s' (by linarith) (by linarith)]; unfold termRSub
        rw [bump_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith)]; norm_num
      have hx_nn := profX_nonneg M u
      rw [hXhalf, hρ10] at hReq
      nlinarith only [hReq, hx_nn, sq_nonneg (P 1)]
    · by_cases hmid : 17 / 2 ≤ tj m s' ∧ tj m s' ≤ 23 / 2
      · have hzs : profZ c u = zp c m := by
          change zS c s' = _
          rw [zS_eq_single c m s' (by linarith) (by linarith)]; unfold termZ
          rw [bump_eq_one (by norm_num) (by norm_num) (by linarith [hmid.1]) (by linarith [hmid.2])]; ring
        exact hne_zp (by rw [← hZ, hZu, hzs])
      · have hxb := outer_x_bounds m ⟨by linarith, by linarith⟩ hmid
        have hm_nn : (0 : ℝ) ≤ (m.val : ℝ) := Nat.cast_nonneg _
        have hx_ge : 8 ≤ profX M u := by change 8 ≤ xS M s'; linarith only [hxb.1, hm_nn]
        nlinarith only [hReq, hx_ge, hX_le, hρ_le, hρ_nn, sq_nonneg (P 1)]
  have hz_lin : profZ c u = hSlope M * s' := by
    change zS c s' = _; unfold zS
    rw [Finset.sum_eq_zero fun m _ => termZ_zero c m s' (hno_zwin m), add_zero]
  have hH_ne : hSlope M ≠ 0 := ne_of_gt (by unfold hSlope; positivity)
  have hs_eq : s' = s := mul_left_cancel₀ hH_ne (by rw [← hz_lin, ← hZu, hZ])
  have hu_eq : u = uOfS M s := by rw [← hs_eq]; exact (uOfS_sOfU u).symm
  obtain ⟨_, _, hx0, _, hw0, hρ1⟩ :=
    balloon_interval_props hM c v hv1 (by linarith only [hv2]) hs_lo
  rcases hYW with hWne | hXYlt
  · apply hWne; rw [hWu]; change wS c s' = 0; rw [hs_eq]; exact hw0
  · rw [hu_eq] at hReq
    change (P 0 - xS M (sOfU M (uOfS M s))) ^ 2 + (P 1) ^ 2 = (cylRho M (uOfS M s)) ^ 2 at hReq
    rw [sOfU_uOfS, hx0, sub_zero, hρ1] at hReq
    linarith only [hReq, hXYlt]

-- 2. Outer slide disjointness: t_cur in [1, 7] or [13, 18]
lemma outer_slide_disjoint {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool)
    (j : Fin M) {t_cur : ℝ}
    (ht : (1 ≤ t_cur ∧ t_cur ≤ 7) ∨ (13 ≤ t_cur ∧ t_cur ≤ 18))
    {P : E4} (hX : P 0 = xS M (20 * (j.val : ℝ) + 2 + t_cur))
    (hZ : P 2 = hSlope M * (20 * (j.val : ℝ) + 2 + t_cur))
    (hW_bound : |P 3 - wS c (20 * (j.val : ℝ) + 2 + t_cur)| ≤ 1)
    (hYW : P 3 ≠ wS c (20 * (j.val : ℝ) + 2 + t_cur) ∨ P 1 = 0) :
    P ∉ Set.range (ribbonEmbed c) := by
  intro hmem
  obtain ⟨u, hu, hZu, hWu, hReq⟩ := mem_range_ribbonEmbed_imp c hmem
  let s_cur := 20 * (j.val : ℝ) + 2 + t_cur
  let s' := sOfU M u
  have htj_cur : tj j s_cur = t_cur := by dsimp only [s_cur]; unfold tj; ring
  have hj_nn : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
  have hj_le : ((j.val : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt j.isLt)
  have ht_range : 1 ≤ t_cur ∧ t_cur ≤ 18 := by
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hH_pos : 0 < hSlope M := by unfold hSlope; positivity
  have hno_zwin : ∀ m : Fin M, tj m s' ≤ 73 / 10 ∨ 127 / 10 ≤ tj m s' := by
    intro m; by_contra hnm
    have hm1 : 73 / 10 < tj m s' := lt_of_not_ge fun h => hnm (Or.inl h)
    have hm2 : tj m s' < 127 / 10 := lt_of_not_ge fun h => hnm (Or.inr h)
    by_cases hmid : 17 / 2 ≤ tj m s' ∧ tj m s' ≤ 23 / 2
    · have hzs : profZ c u = zp c m := by
        change zS c s' = _
        rw [zS_eq_single c m s' (by linarith) (by linarith)]; unfold termZ
        rw [bump_eq_one (by norm_num) (by norm_num) (by linarith [hmid.1]) (by linarith [hmid.2])]; ring
      have heq_zp : hSlope M * s_cur = zp c m := by rw [← hZ, hZu, hzs]
      unfold zp at heq_zp
      have hm_pos : 0 < 4 * ((m.val : ℝ) + 1) := by positivity
      have hm_lt : 4 * ((m.val : ℝ) + 1) < hSlope M := by
        unfold hSlope
        have : (m.val : ℝ) < (M : ℝ) := by exact_mod_cast m.isLt
        linarith
      by_cases hle : ((c m).1.val : ℕ) ≤ j.val
      · have hvj : (((c m).1.val : ℕ) : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hle
        have hsc : 20 * (j.val : ℝ) + 3 ≤ s_cur := by dsimp only [s_cur]; linarith [ht_range.1]
        nlinarith only [heq_zp, hm_lt, hvj, hsc, hH_pos]
      · have hvj : (j.val : ℝ) + 1 ≤ (((c m).1.val : ℕ) : ℝ) := by
          exact_mod_cast (Nat.succ_le_of_lt (lt_of_not_ge hle))
        have hsc : s_cur ≤ 20 * (j.val : ℝ) + 20 := by dsimp only [s_cur]; linarith [ht_range.2]
        nlinarith only [heq_zp, hm_pos, hvj, hsc, hH_pos]
    · -- tj m s' in (7.3, 8.5) or (11.5, 12.7): 15 < |wS c s'| < 27, xS M s' = 8*(m+1), cylRho = 1/10
      have hw'_eq : wS c s' = (10 * sw c m) * (tj m s' - 10) := by
        rw [wS_eq_termW c m s' (by linarith) (by linarith)]; unfold termW
        rw [bump_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith), mul_one]
      have hw'_abs : 15 < |wS c s'| ∧ |wS c s'| < 27 := by
        rw [hw'_eq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_sw, mul_one]
        by_cases hlt : tj m s' < 17 / 2
        · rw [abs_of_neg (by linarith)]; constructor <;> linarith
        · have hgt : 23 / 2 < tj m s' := lt_of_not_ge fun h2 => hmid ⟨le_of_not_gt hlt, h2⟩
          rw [abs_of_pos (by linarith)]; constructor <;> linarith
      have hP3_eq : |P 3| = |wS c s'| := by rw [hWu]; rfl
      have hwb := abs_le.mp hW_bound
      by_cases hout4 : t_cur ≤ 4 ∨ 16 ≤ t_cur
      · have hw_cur0 : wS c s_cur = 0 := by
          rw [wS_eq_termW c j s_cur (by linarith) (by linarith)]
          exact termW_zero c j s_cur (by rwa [htj_cur])
        rw [hw_cur0] at hwb
        have : |P 3| ≤ 1 := abs_le.mpr ⟨by linarith only [hwb.1], by linarith only [hwb.2]⟩
        linarith only [this, hP3_eq, hw'_abs.1]
      · by_cases hdeep : (33 / 5 ≤ t_cur ∧ t_cur ≤ 7) ∨ (13 ≤ t_cur ∧ t_cur ≤ 67 / 5)
        · have hw_cur_eq : wS c s_cur = (10 * sw c j) * (t_cur - 10) := by
            rw [wS_eq_termW c j s_cur (by linarith) (by linarith)]; unfold termW
            rcases hdeep with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              rw [htj_cur, bump_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith), mul_one]
          have hw_cur_ge : 30 ≤ |wS c s_cur| := by
            rw [hw_cur_eq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_sw, mul_one]
            rcases hdeep with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          have htri : |wS c s_cur| ≤ |P 3| + |P 3 - wS c s_cur| := by
            calc |wS c s_cur| = |P 3 + -(P 3 - wS c s_cur)| := by congr 1; ring
              _ ≤ |P.ofLp 3| + |-(P.ofLp 3 - wS c s_cur)| := abs_add_le _ _
              _ = |P 3| + |P 3 - wS c s_cur| := by rw [abs_neg]
          linarith only [hw_cur_ge, htri, hW_bound, hP3_eq, hw'_abs.2]
        · -- 4 < t_cur < 33/5 or 67/5 < t_cur < 16: xS M s_cur = 8*(j+1) + 2
          have hmid_t : (4 < t_cur ∧ t_cur < 33 / 5) ∨ (67 / 5 < t_cur ∧ t_cur < 16) := by
            rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left
              exact ⟨lt_of_not_ge fun hle => hout4 (Or.inl hle),
                     lt_of_not_ge fun hge => hdeep (Or.inl ⟨hge, h2⟩)⟩
            · right
              exact ⟨lt_of_not_ge fun hle => hdeep (Or.inr ⟨h1, hle⟩),
                     lt_of_not_ge fun hge => hout4 (Or.inr hge)⟩
          have hx_cur : xS M s_cur = 8 * ((j.val : ℝ) + 1) + 2 := by
            rw [xS_eq_termX j s_cur (by linarith) (by linarith)]; unfold termX; rw [htj_cur]
            rcases hmid_t with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [bump_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith),
                  bump_eq_zero_of_le (by norm_num) (by linarith),
                  bump_eq_one (by norm_num) (by norm_num) (by linarith) (le_of_lt h2),
                  bump_eq_zero_of_le (by norm_num) (by linarith)]; ring
            · rw [bump_eq_zero_of_ge (by norm_num) (by linarith),
                  bump_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith),
                  bump_eq_zero_of_ge (by norm_num) (by linarith),
                  bump_eq_one (by norm_num) (by norm_num) (le_of_lt h1) (by linarith)]; ring
          have hx_s' : profX M u = 8 * ((m.val : ℝ) + 1) := by
            change xS M s' = _
            rw [xS_eq_termX m s' (by linarith) (by linarith)]; unfold termX
            by_cases hlt : tj m s' < 17 / 2
            · rw [bump_eq_one (by norm_num) (by norm_num) (by linarith) (le_of_lt hlt),
                  bump_eq_zero_of_le (by norm_num) (by linarith),
                  bump_eq_zero_of_ge (by norm_num) (by linarith : (71 / 10 : ℝ) ≤ tj m s'),
                  bump_eq_zero_of_le (by norm_num) (by linarith)]; ring
            · have hgt : 23 / 2 < tj m s' := lt_of_not_ge fun h2 => hmid ⟨le_of_not_gt hlt, h2⟩
              rw [bump_eq_zero_of_ge (by norm_num) (by linarith),
                  bump_eq_one (by norm_num) (by norm_num) (le_of_lt hgt) (by linarith),
                  bump_eq_zero_of_ge (by norm_num) (by linarith),
                  bump_eq_zero_of_le (by norm_num) (by linarith : tj m s' ≤ 129 / 10)]; ring
          have hm_nn : (0 : ℝ) ≤ (m.val : ℝ) := Nat.cast_nonneg _
          have hm_le : ((m.val : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt m.isLt)
          have hρ10 : cylRho M u = 1 / 10 := by
            rw [rho_eq_rS_of_mid M hM (by dsimp only [s'] at hm1; unfold tj at hm1; linarith)
              (by dsimp only [s'] at hm2; unfold tj at hm2; unfold Smax; linarith)]
            change rS M s' = 1 / 10
            rw [rS_eq_single m s' (by linarith) (by linarith)]; unfold termRSub
            rw [bump_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith)]; norm_num
          rw [hX, hx_cur, hx_s', hρ10] at hReq
          have hdiff_ge : 2 ≤ |8 * ((j.val : ℝ) + 1) + 2 - 8 * ((m.val : ℝ) + 1)| := by
            by_cases hle : m.val ≤ j.val
            · have hmj : (m.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hle
              rw [abs_of_nonneg (by linarith)]; linarith
            · have hmj : (j.val : ℝ) + 1 ≤ (m.val : ℝ) := by
                exact_mod_cast (Nat.succ_le_of_lt (lt_of_not_ge hle))
              rw [abs_of_nonpos (by linarith)]; linarith
          have hsq_ge : 4 ≤ (8 * ((j.val : ℝ) + 1) + 2 - 8 * ((m.val : ℝ) + 1)) ^ 2 := by
            rw [← sq_abs]; nlinarith only [hdiff_ge]
          nlinarith only [hReq, hsq_ge, sq_nonneg (P 1)]
  have hz_lin : profZ c u = hSlope M * s' := by
    change zS c s' = _; unfold zS
    rw [Finset.sum_eq_zero fun m _ => termZ_zero c m s' (hno_zwin m), add_zero]
  have hs_eq : s' = s_cur := mul_left_cancel₀ (ne_of_gt hH_pos) (by rw [← hz_lin, ← hZu, hZ])
  rcases hYW with hWne | hY0
  · apply hWne; rw [hWu]; change wS c s' = wS c s_cur; rw [hs_eq]
  · have hu_eq : u = uOfS M s_cur := by rw [← hs_eq]; exact (uOfS_sOfU u).symm
    have hρ_pos : 0 < cylRho M (uOfS M s_cur) :=
      cylRho_pos_of_s hM (by dsimp only [s_cur]; linarith [ht_range.1, hj_nn])
        (by dsimp only [s_cur]; unfold Smax; linarith [ht_range.2, hj_le])
    rw [hu_eq, hX, hY0] at hReq
    change (xS M s_cur - xS M (sOfU M (uOfS M s_cur))) ^ 2 + 0 ^ 2 = (cylRho M (uOfS M s_cur)) ^ 2 at hReq
    rw [sOfU_uOfS] at hReq
    nlinarith only [hReq, hρ_pos]

-- 3. Pivot disjointness at t0 = 7 or t0 = 13
lemma pivot_disjoint {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool)
    (j : Fin M) {t₀ : ℝ} (ht₀ : t₀ = 7 ∨ t₀ = 13)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    {P : E4} (hX : P 0 = xS M (20 * (j.val : ℝ) + 2 + t₀))
    (hZ_b : |P 2 - hSlope M * (20 * (j.val : ℝ) + 2 + t₀)| ≤ 1)
    (hW_b : |P 3 - wS c (20 * (j.val : ℝ) + 2 + t₀)| ≤ 1)
    (hL : 10 * sw c j * (P 2 - hSlope M * (20 * (j.val : ℝ) + 2 + t₀)) -
            hSlope M * (P 3 - wS c (20 * (j.val : ℝ) + 2 + t₀)) ≠ 0 ∨
          (P 1 = 0 ∧ P 2 = hSlope M * (20 * (j.val : ℝ) + 2 + t₀))) :
    P ∉ Set.range (ribbonEmbed c) := by
  intro hmem
  obtain ⟨u, hu, hZu, hWu, hReq⟩ := mem_range_ribbonEmbed_imp c hmem
  let s₀ := 20 * (j.val : ℝ) + 2 + t₀
  let s' := sOfU M u
  have htj₀ : tj j s₀ = t₀ := by dsimp only [s₀]; unfold tj; ring
  have hw₀ : wS c s₀ = (10 * sw c j) * (t₀ - 10) := by
    rw [wS_eq_termW c j s₀ (by rcases ht₀ with rfl | rfl <;> linarith [htj₀])
      (by rcases ht₀ with rfl | rfl <;> linarith [htj₀])]; unfold termW
    rcases ht₀ with rfl | rfl <;>
      rw [htj₀, bump_eq_one (by norm_num) (by norm_num) (by norm_num) (by norm_num), mul_one]
  have hw₀_abs : |wS c s₀| = 30 := by
    rw [hw₀, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_sw, mul_one]
    rcases ht₀ with rfl | rfl <;> norm_num
  have hP3_ge : 29 ≤ |P 3| := by
    have htri : |wS c s₀| ≤ |P 3| + |P 3 - wS c s₀| := by
      calc |wS c s₀| = |P 3 + -(P 3 - wS c s₀)| := by congr 1; ring
        _ ≤ |P 3| + |-(P 3 - wS c s₀)| := abs_add_le _ _
        _ = |P 3| + |P 3 - wS c s₀| := by rw [abs_neg]
    linarith only [hw₀_abs, htri, hW_b]
  have hw'_ne : wS c s' ≠ 0 := by
    intro h0; have : P 3 = 0 := by rw [hWu]; exact h0
    rw [this] at hP3_ge; norm_num at hP3_ge
  obtain ⟨m, hm4, hm16, _⟩ := wS_ne_zero_window c hw'_ne
  have hm_not_zwin : tj m s' ≤ 73 / 10 ∨ 127 / 10 ≤ tj m s' := by
    by_contra hnm
    have h1 : 73 / 10 < tj m s' := lt_of_not_ge fun h => hnm (Or.inl h)
    have h2 : tj m s' < 127 / 10 := lt_of_not_ge fun h => hnm (Or.inr h)
    have hw'_eq : wS c s' = (10 * sw c m) * (tj m s' - 10) := by
      rw [wS_eq_termW c m s' (by linarith) (by linarith)]; unfold termW
      rw [bump_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith), mul_one]
    have hw'_lt : |wS c s'| < 27 := by
      rw [hw'_eq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_sw, mul_one]
      have : |tj m s' - 10| < 27 / 10 := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith
    have : P 3 = wS c s' := hWu
    rw [this] at hP3_ge; linarith only [hP3_ge, hw'_lt]
  have hz_lin : P 2 = hSlope M * s' := by
    rw [hZu]; change zS c s' = _; unfold zS
    rw [Finset.sum_eq_zero fun k _ => termZ_zero c k s'
      (by
        by_cases hkm : k = m
        · subst hkm; exact hm_not_zwin
        · have hne : k.val ≠ m.val := fun h => hkm (Fin.ext h)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · right; have : ((k.val : ℝ) + 1) ≤ (m.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
            unfold tj at hm4 ⊢; linarith
          · left; have : ((m.val : ℝ) + 1) ≤ (k.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt)
            unfold tj at hm16 ⊢; linarith), add_zero]
  have hM_r : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hH_ge : 24 ≤ hSlope M := by unfold hSlope; linarith only [hM_r]
  have hs_diff : |s' - s₀| ≤ 1 / 24 := by
    have hmul : hSlope M * |s' - s₀| ≤ 1 := by
      have : |hSlope M * (s' - s₀)| ≤ 1 := by
        rw [show hSlope M * (s' - s₀) = P 2 - hSlope M * s₀ by rw [hz_lin]; ring]; exact hZ_b
      rwa [abs_mul, abs_of_pos (by linarith only [hH_ge])] at this
    nlinarith only [hmul, hH_ge, abs_nonneg (s' - s₀)]
  have hsd := abs_le.mp hs_diff
  have htj_s'_close : |tj j s' - t₀| ≤ 1 / 24 := by
    rw [show tj j s' - t₀ = s' - s₀ by dsimp only [s₀]; unfold tj; ring]; exact hs_diff
  have htjc := abs_le.mp htj_s'_close
  have hw'_lin : P 3 = (10 * sw c j) * (tj j s' - 10) := by
    rw [hWu]; change wS c s' = _
    rw [wS_eq_termW c j s' (by rcases ht₀ with rfl | rfl <;> linarith [htjc.1])
      (by rcases ht₀ with rfl | rfl <;> linarith [htjc.2])]; unfold termW
    rw [bump_eq_one (by norm_num) (by norm_num)
      (by rcases ht₀ with rfl | rfl <;> linarith [htjc.1])
      (by rcases ht₀ with rfl | rfl <;> linarith [htjc.2]), mul_one]
  have hL_zero : 10 * sw c j * (P 2 - hSlope M * s₀) - hSlope M * (P 3 - wS c s₀) = 0 := by
    rw [hz_lin, hw'_lin, hw₀]
    have : tj j s' - 10 - (t₀ - 10) = s' - s₀ := by dsimp only [s₀]; unfold tj; ring
    calc 10 * sw c j * (hSlope M * s' - hSlope M * s₀) -
          hSlope M * (10 * sw c j * (tj j s' - 10) - 10 * sw c j * (t₀ - 10))
        = 10 * sw c j * hSlope M * ((s' - s₀) - (tj j s' - 10 - (t₀ - 10))) := by ring
      _ = 0 := by rw [this, sub_self, mul_zero]
  rcases hL with hLne | ⟨hY0, hZeq⟩
  · exact hLne hL_zero
  · have hs_eq : s' = s₀ := mul_left_cancel₀ (by linarith only [hH_ge]) (by rw [← hz_lin, hZeq])
    have hu_eq : u = uOfS M s₀ := by rw [← hs_eq]; exact (uOfS_sOfU u).symm
    have hj_nn : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
    have hj_le : ((j.val : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt j.isLt)
    have hρ_pos : 0 < cylRho M (uOfS M s₀) :=
      cylRho_pos_of_s hM (by dsimp only [s₀]; rcases ht₀ with rfl | rfl <;> linarith)
        (by dsimp only [s₀]; unfold Smax; rcases ht₀ with rfl | rfl <;> linarith)
    rw [hu_eq, hX, hY0] at hReq
    change (xS M s₀ - xS M (sOfU M (uOfS M s₀))) ^ 2 + 0 ^ 2 = (cylRho M (uOfS M s₀)) ^ 2 at hReq
    rw [sOfU_uOfS] at hReq
    nlinarith only [hReq, hρ_pos]

-- 4. Inner W-slide disjointness: t_cur in [7, 19/2] or [21/2, 13]
lemma inner_wslide_disjoint {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool)
    (j : Fin M) {t_cur : ℝ}
    (ht : (7 ≤ t_cur ∧ t_cur ≤ 19 / 2) ∨ (21 / 2 ≤ t_cur ∧ t_cur ≤ 13))
    {P : E4} (hX : P 0 = xS M (20 * (j.val : ℝ) + 2 + t_cur))
    (hZ_b : |P 2 - zS c (20 * (j.val : ℝ) + 2 + t_cur)| ≤ 1)
    (hW : P 3 = wS c (20 * (j.val : ℝ) + 2 + t_cur))
    (hZY : P 2 ≠ zS c (20 * (j.val : ℝ) + 2 + t_cur) ∨ P 1 = 0) :
    P ∉ Set.range (ribbonEmbed c) := by
  intro hmem
  obtain ⟨u, hu, hZu, hWu, hReq⟩ := mem_range_ribbonEmbed_imp c hmem
  let s_cur := 20 * (j.val : ℝ) + 2 + t_cur
  let s' := sOfU M u
  have htj_cur : tj j s_cur = t_cur := by dsimp only [s_cur]; unfold tj; ring
  have ht_range : 7 ≤ t_cur ∧ t_cur ≤ 13 := by
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hw_cur : wS c s_cur = (10 * sw c j) * (t_cur - 10) := by
    rw [wS_eq_termW c j s_cur (by linarith) (by linarith)]; unfold termW
    rw [htj_cur, bump_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith), mul_one]
  have hw_cur_abs : |wS c s_cur| = 10 * |t_cur - 10| := by
    rw [hw_cur, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_sw, mul_one]
  have ht_gap : 1 / 2 ≤ |t_cur - 10| := by
    rcases ht with ⟨_, h2⟩ | ⟨h1, _⟩
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hw'_ne : wS c s' ≠ 0 := by
    intro h0; have : |P 3| = 0 := by rw [hWu]; change |wS c s'| = 0; rw [h0, abs_zero]
    rw [hW, hw_cur_abs] at this; linarith only [this, ht_gap]
  obtain ⟨m, hm4, hm16, _⟩ := wS_ne_zero_window c hw'_ne
  have hm_nn : (0 : ℝ) ≤ (m.val : ℝ) := Nat.cast_nonneg _
  have hm_le : ((m.val : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt m.isLt)
  have hρ10 : cylRho M u = 1 / 10 := by
    rw [rho_eq_rS_of_mid M hM (by dsimp only [s'] at hm4; unfold tj at hm4; linarith)
      (by dsimp only [s'] at hm16; unfold tj at hm16; unfold Smax; linarith)]
    change rS M s' = 1 / 10
    rw [rS_eq_single m s' (by linarith) (by linarith)]; unfold termRSub
    rw [bump_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith)]; norm_num
  have hH_pos : 0 < hSlope M := by unfold hSlope; positivity
  -- Goal reduces to proving s' = s_cur!
  suffices hs_eq : s' = s_cur by
    rcases hZY with hZne | hY0
    · apply hZne; rw [hZu]; change zS c s' = zS c s_cur; rw [hs_eq]
    · have hu_eq : u = uOfS M s_cur := by rw [← hs_eq]; exact (uOfS_sOfU u).symm
      rw [hu_eq, hX, hY0] at hReq
      change (xS M s_cur - xS M (sOfU M (uOfS M s_cur))) ^ 2 + 0 ^ 2 = (cylRho M (uOfS M s_cur)) ^ 2 at hReq
      rw [sOfU_uOfS, ← hu_eq, hρ10] at hReq
      norm_num at hReq
  by_cases hm_mid : 17 / 2 ≤ tj m s' ∧ tj m s' ≤ 23 / 2
  · have hw'_eq : wS c s' = (10 * sw c m) * (tj m s' - 10) := by
      rw [wS_eq_termW c m s' (by linarith) (by linarith)]; unfold termW
      rw [bump_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith), mul_one]
    have hw'_le15 : |wS c s'| ≤ 15 := by
      rw [hw'_eq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_sw, mul_one]
      have : |tj m s' - 10| ≤ 3 / 2 := abs_le.mpr ⟨by linarith [hm_mid.1], by linarith [hm_mid.2]⟩
      linarith
    have hP3_eq : wS c s_cur = wS c s' := by rw [← hW, hWu]; rfl
    have ht_cur_mid : 17 / 2 ≤ t_cur ∧ t_cur ≤ 23 / 2 := by
      have habs_le : |t_cur - 10| ≤ 3 / 2 := by
        have : 10 * |t_cur - 10| ≤ 15 := by rw [← hw_cur_abs, hP3_eq]; exact hw'_le15
        linarith
      have hb := abs_le.mp habs_le
      exact ⟨by linarith, by linarith⟩
    have hzs_cur : zS c s_cur = zp c j := by
      rw [zS_eq_single c j s_cur (by linarith) (by linarith)]; unfold termZ
      rw [htj_cur, bump_eq_one (by norm_num) (by norm_num)
        (by linarith [ht_cur_mid.1]) (by linarith [ht_cur_mid.2])]; ring
    have hzs' : P 2 = zp c m := by
      rw [hZu]; change zS c s' = _
      rw [zS_eq_single c m s' (by linarith) (by linarith)]; unfold termZ
      rw [bump_eq_one (by norm_num) (by norm_num)
        (by linarith [hm_mid.1]) (by linarith [hm_mid.2])]; ring
    have hmj : m = j := by
      by_contra hne
      have hsep := zp_sep c hne
      rw [hzs', hzs_cur] at hZ_b
      linarith only [hsep, hZ_b]
    subst j
    have heq_w : (10 * sw c m) * (t_cur - 10) = (10 * sw c m) * (tj m s' - 10) := by
      rw [← hw_cur, ← hw'_eq]; exact hP3_eq
    have hsw_ne : 10 * sw c m ≠ 0 := mul_ne_zero (by norm_num) (sw_ne_zero c m)
    have htj_eq : t_cur - 10 = tj m s' - 10 := mul_left_cancel₀ hsw_ne heq_w
    dsimp only [s_cur]; unfold tj at htj_eq; linarith only [htj_eq]
  · -- tj m s' not in [8.5, 11.5]
    by_cases ht_cur_mid : 17 / 2 ≤ t_cur ∧ t_cur ≤ 23 / 2
    · exfalso
      -- On [8.5, 11.5], zS c s_cur = zp c j and |wS c s_cur| <= 15
      have hzs_cur : zS c s_cur = zp c j := by
        rw [zS_eq_single c j s_cur (by linarith) (by linarith)]; unfold termZ
        rw [htj_cur, bump_eq_one (by norm_num) (by norm_num)
          (by linarith [ht_cur_mid.1]) (by linarith [ht_cur_mid.2])]; ring
      have hw_le15 : |wS c s'| ≤ 15 := by
        rw [show wS c s' = P 3 from hWu.symm, hW, hw_cur_abs]
        have : |t_cur - 10| ≤ 3 / 2 := abs_le.mpr ⟨by linarith [ht_cur_mid.1], by linarith [ht_cur_mid.2]⟩
        linarith
      -- Thus tj m s' cannot be in (73/10, 127/10) (where |wS c s'| > 15 outside [8.5, 11.5])
      have hm_out_z : tj m s' ≤ 73 / 10 ∨ 127 / 10 ≤ tj m s' := by
        by_contra hnz
        have hz1 : 73 / 10 < tj m s' := lt_of_not_ge fun h => hnz (Or.inl h)
        have hz2 : tj m s' < 127 / 10 := lt_of_not_ge fun h => hnz (Or.inr h)
        have hw'_eq : wS c s' = (10 * sw c m) * (tj m s' - 10) := by
          rw [wS_eq_termW c m s' (by linarith) (by linarith)]; unfold termW
          rw [bump_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith), mul_one]
        have hw'_gt15 : 15 < |wS c s'| := by
          rw [hw'_eq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_sw, mul_one]
          by_cases hlt : tj m s' < 17 / 2
          · rw [abs_of_neg (by linarith)]; linarith
          · have hgt : 23 / 2 < tj m s' := lt_of_not_ge fun h2 => hm_mid ⟨le_of_not_gt hlt, h2⟩
            rw [abs_of_pos (by linarith)]; linarith
        linarith only [hw_le15, hw'_gt15]
      have hz'_lin : P 2 = hSlope M * s' := by
        rw [hZu]; change zS c s' = _
        rw [zS_eq_single c m s' (by linarith) (by linarith), termZ_zero c m s' hm_out_z, add_zero]
      rw [hzs_cur, hz'_lin] at hZ_b
      have hzb := abs_le.mp hZ_b
      have hj_pos : 1 ≤ ((j.val : ℝ) + 1) := by have : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _; linarith
      have hj_lt : 4 * ((j.val : ℝ) + 1) + 1 < hSlope M := by
        unfold hSlope
        have : ((j.val : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt j.isLt)
        linarith
      unfold zp at hzb
      have hs'_lo : 20 * (((c j).1.val : ℕ) : ℝ) + 2 < s' := by nlinarith only [hzb.1, hj_pos, hH_pos]
      have hs'_hi : s' < 20 * (((c j).1.val : ℕ) : ℝ) + 3 := by nlinarith only [hzb.2, hj_lt, hH_pos]
      by_cases hlt : m.val < (c j).1.val
      · have hmv : ((m.val : ℝ) + 1) ≤ (((c j).1.val : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
        unfold tj at hm16; linarith only [hs'_lo, hm16, hmv]
      · have hmv : (((c j).1.val : ℕ) : ℝ) ≤ (m.val : ℝ) := by exact_mod_cast (Nat.le_of_not_lt hlt)
        unfold tj at hm4; linarith only [hs'_hi, hm4, hmv]
    · -- Both tj m s' and t_cur are outside [8.5, 11.5]: outer_x_bounds forces m = j!
      have hxb_m := outer_x_bounds m ⟨hm4, hm16⟩ hm_mid
      have hxb_j := outer_x_bounds j ⟨by rw [htj_cur]; linarith, by rw [htj_cur]; linarith⟩
        (by rw [htj_cur]; exact ht_cur_mid)
      have hdx : |xS M s_cur - xS M s'| ≤ 1 / 10 := by
        rw [hX, hρ10] at hReq
        have hsq : (xS M s_cur - xS M s') ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
          change (xS M s_cur - profX M u) ^ 2 + (P 1) ^ 2 = (1 / 10) ^ 2 at hReq
          have : profX M u = xS M s' := rfl
          rw [this] at hReq; nlinarith only [hReq, sq_nonneg (P 1)]
        simpa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)] using sq_le_sq.mp hsq
      have hdxb := abs_le.mp hdx
      have hmj : m = j := by
        by_contra hne
        rcases lt_or_gt_of_ne (fun h : m.val = j.val => hne (Fin.ext h)) with hlt | hgt
        · have h1 : ((m.val : ℝ) + 1) ≤ (j.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
          linarith only [hxb_m.2, hxb_j.1, hdxb.2, h1]
        · have h1 : ((j.val : ℝ) + 1) ≤ (m.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt)
          linarith only [hxb_j.2, hxb_m.1, hdxb.1, h1]
      subst j
      -- Now m = j! Rule out tj m s' <= 6.5 and 13.5 <= tj m s'
      have hM_r : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hH_ge : 24 ≤ hSlope M := by unfold hSlope; linarith only [hM_r]
      have hP3_eq : wS c s_cur = wS c s' := by rw [← hW, hWu]; rfl
      have htj_65_135 : 13 / 2 ≤ tj m s' ∧ tj m s' ≤ 27 / 2 := by
        constructor
        · by_contra hlt65
          have hle66 : tj m s' ≤ 33 / 5 := by linarith
          have hx'_plus2 : xS M s' = 8 * ((m.val : ℝ) + 1) + 2 := by
            rw [xS_eq_termX m s' (by linarith) (by linarith)]; unfold termX
            rw [bump_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith),
                bump_eq_zero_of_le (by norm_num) (by linarith),
                bump_eq_one (by norm_num) (by norm_num) (by linarith) hle66,
                bump_eq_zero_of_le (by norm_num) (by linarith)]; ring
          by_cases ht71 : 71 / 10 ≤ t_cur
          · have hx_cur_base : xS M s_cur = 8 * ((m.val : ℝ) + 1) := by
              rw [xS_eq_termX m s_cur (by linarith) (by linarith)]; unfold termX; rw [htj_cur]
              by_cases ht_left : t_cur < 17 / 2
              · rw [bump_eq_one (by norm_num) (by norm_num) (by linarith) (le_of_lt ht_left),
                    bump_eq_zero_of_le (by norm_num) (by linarith),
                    bump_eq_zero_of_ge (by norm_num) ht71,
                    bump_eq_zero_of_le (by norm_num) (by linarith)]; ring
              · have ht_right : 23 / 2 < t_cur := lt_of_not_ge fun h2 => ht_cur_mid ⟨le_of_not_gt ht_left, h2⟩
                -- Wait: if t_cur > 11.5, sw * wS c s_cur > 0 while sw * wS c s' < 0!
                exfalso
                have hsw_sq := sw_sq c m
                have h1 : 0 < sw c m * wS c s_cur := by
                  rw [hw_cur]
                  have : sw c m * (10 * sw c m * (t_cur - 10)) = 10 * (sw c m * sw c m) * (t_cur - 10) := by ring
                  rw [this, hsw_sq]; linarith
                have h2 : sw c m * wS c s' ≤ 0 := by
                  rw [wS_eq_termW c m s' (by linarith) (by linarith)]; unfold termW
                  have hb_nn := bump_nonneg 4 (13/2) (27/2) 16 (tj m s')
                  have : sw c m * (10 * sw c m * (tj m s' - 10) * bump 4 (13/2) (27/2) 16 (tj m s')) =
                    10 * (sw c m * sw c m) * (tj m s' - 10) * bump 4 (13/2) (27/2) 16 (tj m s') := by ring
                  rw [this, hsw_sq]; nlinarith only [hle66, hb_nn]
                rw [hP3_eq] at h1; linarith only [h1, h2]
            linarith only [hx'_plus2, hx_cur_base, hdxb.1]
          · -- 7 <= t_cur < 7.1 and tj m s' < 6.5: both zS are linear, separated by >= 0.5 * 24 = 12 > 1!
            have hz_cur_lin : zS c s_cur = hSlope M * s_cur := by
              rw [zS_eq_single c m s_cur (by linarith) (by linarith),
                  termZ_zero c m s_cur (Or.inl (by rw [htj_cur]; linarith)), add_zero]
            have hz'_lin : P 2 = hSlope M * s' := by
              rw [hZu]; change zS c s' = _
              rw [zS_eq_single c m s' (by linarith) (by linarith),
                  termZ_zero c m s' (Or.inl (by linarith)), add_zero]
            rw [hz_cur_lin, hz'_lin] at hZ_b
            have hzb := abs_le.mp hZ_b
            have hs_gap : 1 / 2 ≤ s_cur - s' := by
              have : s_cur - s' = t_cur - tj m s' := by dsimp only [s_cur]; unfold tj; ring
              linarith [ht_range.1]
            nlinarith only [hzb.1, hs_gap, hH_ge]
        · by_contra hgt135
          have hge134 : 67 / 5 ≤ tj m s' := by linarith
          have hx'_plus2 : xS M s' = 8 * ((m.val : ℝ) + 1) + 2 := by
            rw [xS_eq_termX m s' (by linarith) (by linarith)]; unfold termX
            rw [bump_eq_zero_of_ge (by norm_num) (by linarith),
                bump_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith),
                bump_eq_zero_of_ge (by norm_num) (by linarith),
                bump_eq_one (by norm_num) (by norm_num) hge134 (by linarith)]; ring
          by_cases ht129 : t_cur ≤ 129 / 10
          · have hx_cur_base : xS M s_cur = 8 * ((m.val : ℝ) + 1) := by
              rw [xS_eq_termX m s_cur (by linarith) (by linarith)]; unfold termX; rw [htj_cur]
              by_cases ht_right : 23 / 2 < t_cur
              · rw [bump_eq_zero_of_ge (by norm_num) (by linarith),
                    bump_eq_one (by norm_num) (by norm_num) (le_of_lt ht_right) (by linarith),
                    bump_eq_zero_of_ge (by norm_num) (by linarith),
                    bump_eq_zero_of_le (by norm_num) ht129]; ring
              · have ht_left : t_cur < 17 / 2 :=
                  lt_of_not_ge fun h1 => ht_cur_mid ⟨h1, le_of_not_gt ht_right⟩
                exfalso
                have hsw_sq := sw_sq c m
                have h1 : sw c m * wS c s_cur < 0 := by
                  rw [hw_cur]
                  have : sw c m * (10 * sw c m * (t_cur - 10)) = 10 * (sw c m * sw c m) * (t_cur - 10) := by ring
                  rw [this, hsw_sq]; linarith
                have h2 : 0 ≤ sw c m * wS c s' := by
                  rw [wS_eq_termW c m s' (by linarith) (by linarith)]; unfold termW
                  have hb_nn := bump_nonneg 4 (13/2) (27/2) 16 (tj m s')
                  have : sw c m * (10 * sw c m * (tj m s' - 10) * bump 4 (13/2) (27/2) 16 (tj m s')) =
                    10 * (sw c m * sw c m) * (tj m s' - 10) * bump 4 (13/2) (27/2) 16 (tj m s') := by ring
                  rw [this, hsw_sq]; nlinarith only [hge134, hb_nn]
                rw [hP3_eq] at h1; linarith only [h1, h2]
            linarith only [hx'_plus2, hx_cur_base, hdxb.1]
          · -- 12.9 < t_cur <= 13 and tj m s' > 13.5: both zS are linear, separated by >= 0.5 * 24 = 12 > 1!
            have hz_cur_lin : zS c s_cur = hSlope M * s_cur := by
              rw [zS_eq_single c m s_cur (by linarith) (by linarith),
                  termZ_zero c m s_cur (Or.inr (by rw [htj_cur]; linarith)), add_zero]
            have hz'_lin : P 2 = hSlope M * s' := by
              rw [hZu]; change zS c s' = _
              rw [zS_eq_single c m s' (by linarith) (by linarith),
                  termZ_zero c m s' (Or.inr (by linarith)), add_zero]
            rw [hz_cur_lin, hz'_lin] at hZ_b
            have hzb := abs_le.mp hZ_b
            have hs_gap : 1 / 2 ≤ s' - s_cur := by
              have : s' - s_cur = tj m s' - t_cur := by dsimp only [s_cur]; unfold tj; ring
              linarith [ht_range.2]
            nlinarith only [hzb.2, hs_gap, hH_ge]
      have hw'_lin : wS c s' = (10 * sw c m) * (tj m s' - 10) := by
        rw [wS_eq_termW c m s' (by linarith) (by linarith)]; unfold termW
        rw [bump_eq_one (by norm_num) (by norm_num) htj_65_135.1 htj_65_135.2, mul_one]
      have heq_w : (10 * sw c m) * (t_cur - 10) = (10 * sw c m) * (tj m s' - 10) := by
        rw [← hw_cur, ← hw'_lin]; exact hP3_eq
      have hsw_ne : 10 * sw c m ≠ 0 := mul_ne_zero (by norm_num) (sw_ne_zero c m)
      have htj_eq : t_cur - 10 = tj m s' - 10 := mul_left_cancel₀ hsw_ne heq_w
      dsimp only [s_cur]; unfold tj at htj_eq; linarith only [htj_eq]

-- 5. Slice X = 0 disjointness for the stacked cube around Crossing j
lemma slice_X0_not_mem_range {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool)
    (j : Fin M) {P : E4}
    (hX : P 0 = 0) (hY_nn : 0 ≤ P 1)
    (hZ_b : |P 2 - zp c j| ≤ 1) (hW_b : |P 3| ≤ 5)
    (hno_cross : P 1 ≠ 1 / 10 ∨ P 2 ≠ zp c j)
    (hno_bal : P 1 ≠ 1 ∨ P 3 ≠ 0) :
    P ∉ Set.range (ribbonEmbed c) := by
  intro hmem
  obtain ⟨u, hu, hZu, hWu, hReq⟩ := mem_range_ribbonEmbed_imp c hmem
  let s := sOfU M u
  by_cases hw0 : wS c s = 0
  · have hP3_0 : P 3 = 0 := by rw [hWu]; exact hw0
    have hno_zwin : ∀ m : Fin M, tj m s ≤ 73 / 10 ∨ 127 / 10 ≤ tj m s := by
      intro m; by_contra hnm
      have hm1 : 73 / 10 < tj m s := lt_of_not_ge fun h => hnm (Or.inl h)
      have hm2 : tj m s < 127 / 10 := lt_of_not_ge fun h => hnm (Or.inr h)
      have hwm : wS c s = (10 * sw c m) * (tj m s - 10) := by
        rw [wS_eq_termW c m s (by linarith) (by linarith)]; unfold termW
        rw [bump_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith), mul_one]
      rw [hw0] at hwm
      have htj10 : tj m s = 10 := by
        have hsw_ne : 10 * sw c m ≠ 0 := mul_ne_zero (by norm_num) (sw_ne_zero c m)
        have := mul_left_cancel₀ hsw_ne (hwm.symm.trans (mul_zero _).symm)
        linarith
      have hzm : P 2 = zp c m := by
        rw [hZu]; change zS c s = _
        rw [zS_eq_single c m s (by linarith) (by linarith)]; unfold termZ
        rw [htj10, bump_eq_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; ring
      have hmj : m = j := by
        by_contra hne
        have hsep := zp_sep c hne
        rw [hzm] at hZ_b; linarith only [hsep, hZ_b]
      subst j
      have hxm : profX M u = 0 := by
        change xS M s = 0
        rw [xS_eq_termX m s (by linarith) (by linarith)]; unfold termX; rw [htj10]
        rw [bump_eq_zero_of_ge (by norm_num) (by norm_num : (46/5 : ℝ) ≤ 10),
            bump_eq_zero_of_le (by norm_num) (by norm_num : (10 : ℝ) ≤ 54/5),
            bump_eq_zero_of_ge (by norm_num) (by norm_num : (71/10 : ℝ) ≤ 10),
            bump_eq_zero_of_le (by norm_num) (by norm_num : (10 : ℝ) ≤ 129/10)]; ring
      have hm_nn : (0 : ℝ) ≤ (m.val : ℝ) := Nat.cast_nonneg _
      have hm_le : ((m.val : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt m.isLt)
      have hρ10 : cylRho M u = 1 / 10 := by
        rw [rho_eq_rS_of_mid M hM (by dsimp only [s] at htj10; unfold tj at htj10; linarith)
          (by dsimp only [s] at htj10; unfold tj at htj10; unfold Smax; linarith)]
        change rS M s = 1 / 10
        rw [rS_eq_single m s (by linarith) (by linarith)]; unfold termRSub
        rw [htj10, bump_eq_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
      rw [hX, hxm, hρ10] at hReq
      have hY10 : P 1 = 1 / 10 := by nlinarith only [hReq, hY_nn]
      rcases hno_cross with h1 | h2
      · exact h1 hY10
      · exact h2 hzm
    have hz_lin : P 2 = hSlope M * s := by
      rw [hZu]; change zS c s = _; unfold zS
      rw [Finset.sum_eq_zero fun m _ => termZ_zero c m s (hno_zwin m), add_zero]
    have hH_pos : 0 < hSlope M := by unfold hSlope; positivity
    have hj_pos : 1 ≤ ((j.val : ℝ) + 1) := by have : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _; linarith
    have hj_lt : 4 * ((j.val : ℝ) + 1) + 1 < hSlope M := by
      unfold hSlope
      have : ((j.val : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt j.isLt)
      linarith
    have hzb := abs_le.mp hZ_b
    rw [hz_lin] at hzb; unfold zp at hzb
    have hs_lo : 20 * (((c j).1.val : ℕ) : ℝ) + 2 < s := by nlinarith only [hzb.1, hj_pos, hH_pos]
    have hs_hi : s < 20 * (((c j).1.val : ℕ) : ℝ) + 3 := by nlinarith only [hzb.2, hj_lt, hH_pos]
    have hv_nn : (0 : ℝ) ≤ (((c j).1.val : ℕ) : ℝ) := Nat.cast_nonneg _
    obtain ⟨_, _, hx0, _, _, hρ1⟩ :=
      balloon_interval_props hM c (c j).1 (s := s) (by linarith only [hs_lo])
        (by linarith only [hs_hi]) (by linarith only [hs_lo, hv_nn])
    have hu_eq : u = uOfS M s := (uOfS_sOfU u).symm
    rw [hX] at hReq
    change (0 - xS M s) ^ 2 + (P 1) ^ 2 = (cylRho M u) ^ 2 at hReq
    rw [hu_eq, hx0, hρ1] at hReq
    have hY1 : P 1 = 1 := by nlinarith only [hReq, hY_nn]
    rcases hno_bal with h1 | h2
    · exact h1 hY1
    · exact h2 hP3_0
  · obtain ⟨m, hm4, hm16, _⟩ := wS_ne_zero_window c hw0
    have hρ_le : cylRho M u ≤ 1 := le_trans (rho_le_rS M hu) (rS_bounds M s).2
    have hρ_nn : 0 ≤ cylRho M u := mul_nonneg (le_of_lt (profR_pos M hM u hu)) (Real.sqrt_nonneg _)
    have hm_mid : 17 / 2 ≤ tj m s ∧ tj m s ≤ 23 / 2 := by
      by_contra hnot
      have hxb := outer_x_bounds m ⟨hm4, hm16⟩ hnot
      have hm_nn : (0 : ℝ) ≤ (m.val : ℝ) := Nat.cast_nonneg _
      have hx_ge : 8 ≤ profX M u := by change 8 ≤ xS M s; linarith only [hxb.1, hm_nn]
      rw [hX] at hReq
      nlinarith only [hReq, hx_ge, hρ_le, hρ_nn, sq_nonneg (P 1)]
    have hzm : P 2 = zp c m := by
      rw [hZu]; change zS c s = _
      rw [zS_eq_single c m s (by linarith) (by linarith)]; unfold termZ
      rw [bump_eq_one (by norm_num) (by norm_num)
        (by linarith [hm_mid.1]) (by linarith [hm_mid.2])]; ring
    have hmj : m = j := by
      by_contra hne
      have hsep := zp_sep c hne
      rw [hzm] at hZ_b; linarith only [hsep, hZ_b]
    subst j
    have hwm : P 3 = (10 * sw c m) * (tj m s - 10) := by
      rw [hWu]; change wS c s = _
      rw [wS_eq_termW c m s (by linarith) (by linarith)]; unfold termW
      rw [bump_eq_one (by norm_num) (by norm_num) (by linarith [hm_mid.1]) (by linarith [hm_mid.2]), mul_one]
    have htj_half : |tj m s - 10| ≤ 1 / 2 := by
      rw [hwm, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_sw, mul_one] at hW_b
      linarith only [hW_b]
    have htjb := abs_le.mp htj_half
    have hxm : profX M u = 0 := by
      change xS M s = 0
      rw [xS_eq_termX m s (by linarith) (by linarith)]; unfold termX
      rw [bump_eq_zero_of_ge (by norm_num) (by linarith [htjb.1] : (46/5 : ℝ) ≤ tj m s),
          bump_eq_zero_of_le (by norm_num) (by linarith [htjb.2] : tj m s ≤ 54/5),
          bump_eq_zero_of_ge (by norm_num) (by linarith [htjb.1] : (71/10 : ℝ) ≤ tj m s),
          bump_eq_zero_of_le (by norm_num) (by linarith [htjb.2] : tj m s ≤ 129/10)]; ring
    have hm_nn : (0 : ℝ) ≤ (m.val : ℝ) := Nat.cast_nonneg _
    have hm_le : ((m.val : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt m.isLt)
    have hρ10 : cylRho M u = 1 / 10 := by
      rw [rho_eq_rS_of_mid M hM (by dsimp only [s] at htjb; unfold tj at htjb; linarith)
        (by dsimp only [s] at htjb; unfold tj at htjb; unfold Smax; linarith)]
      change rS M s = 1 / 10
      rw [rS_eq_single m s (by linarith) (by linarith)]; unfold termRSub
      rw [bump_eq_one (by norm_num) (by norm_num) (by linarith [htjb.1]) (by linarith [htjb.2])]; norm_num
    rw [hX, hxm, hρ10] at hReq
    have hY10 : P 1 = 1 / 10 := by nlinarith only [hReq, hY_nn]
    rcases hno_cross with h1 | h2
    · exact h1 hY10
    · exact h2 hzm

lemma mkRectLoop_eq {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool)
    {X₀ Y_low Z₁ W₁ Z₂ W₂ X₀' Y_low' Z₁' W₁' Z₂' W₂' : ℝ}
    (hX : X₀ = X₀') (hY : Y_low = Y_low')
    (hZ1 : Z₁ = Z₁') (hW1 : W₁ = W₁') (hZ2 : Z₂ = Z₂') (hW2 : W₂ = W₂')
    (hD1 : ∀ t : unitInterval, pt4 X₀ ((1 - t.1) * 2 + t.1 * Y_low) Z₁ W₁ ∉ Set.range (ribbonEmbed c))
    (hB : ∀ t : unitInterval,
      pt4 X₀ Y_low ((1 - t.1) * Z₁ + t.1 * Z₂) ((1 - t.1) * W₁ + t.1 * W₂) ∉ Set.range (ribbonEmbed c))
    (hD2 : ∀ t : unitInterval, pt4 X₀ ((1 - t.1) * 2 + t.1 * Y_low) Z₂ W₂ ∉ Set.range (ribbonEmbed c))
    (hD1' : ∀ t : unitInterval, pt4 X₀' ((1 - t.1) * 2 + t.1 * Y_low') Z₁' W₁' ∉ Set.range (ribbonEmbed c))
    (hB' : ∀ t : unitInterval,
      pt4 X₀' Y_low' ((1 - t.1) * Z₁' + t.1 * Z₂') ((1 - t.1) * W₁' + t.1 * W₂') ∉ Set.range (ribbonEmbed c))
    (hD2' : ∀ t : unitInterval, pt4 X₀' ((1 - t.1) * 2 + t.1 * Y_low') Z₂' W₂' ∉ Set.range (ribbonEmbed c)) :
    mkRectLoop hM c X₀ Y_low Z₁ W₁ Z₂ W₂ hD1 hB hD2 =
      mkRectLoop hM c X₀' Y_low' Z₁' W₁' Z₂' W₂' hD1' hB' hD2' := by
  subst hX; subst hY; subst hZ1; subst hW1; subst hZ2; subst hW2; rfl

lemma mkRectLoop_homotopic_step {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool)
    {X₀ Y₀ Z₁₀ W₁₀ Z₂₀ W₂₀ X₁ Y₁ Z₁₁ W₁₁ Z₂₁ W₂₁ : ℝ}
    {d1₀ b₀ d2₀ d1₁ b₁ d2₁}
    (h : (mkRectLoop hM c X₀ Y₀ Z₁₀ W₁₀ Z₂₀ W₂₀ d1₀ b₀ d2₀).Homotopic
         (mkRectLoop hM c X₁ Y₁ Z₁₁ W₁₁ Z₂₁ W₂₁ d1₁ b₁ d2₁))
    {X₀' Y₀' Z₁₀' W₁₀' Z₂₀' W₂₀' : ℝ} {d1₀' b₀' d2₀'}
    (hx : X₀' = X₀) (hy : Y₀' = Y₀) (hz1 : Z₁₀' = Z₁₀) (hw1 : W₁₀' = W₁₀)
    (hz2 : Z₂₀' = Z₂₀) (hw2 : W₂₀' = W₂₀) :
    Path.Homotopic.Quotient.mk (mkRectLoop hM c X₀' Y₀' Z₁₀' W₁₀' Z₂₀' W₂₀' d1₀' b₀' d2₀') =
      Path.Homotopic.Quotient.mk (mkRectLoop hM c X₁ Y₁ Z₁₁ W₁₁ Z₂₁ W₂₁ d1₁ b₁ d2₁) := by
  rw [mkRectLoop_eq hM c hx hy hz1 hw1 hz2 hw2 d1₀' b₀' d2₀' d1₀ b₀ d2₀]
  exact Path.Homotopic.Quotient.eq.mpr h

-- Crossing target loops LinLoop, LoutLoop, gammaLoop, gammaPosLoop
def z1Cross {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (j : Fin M) : ℝ := zp c j - sw c j
def z2Cross {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (j : Fin M) : ℝ := zp c j + sw c j
def wInCross {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (j : Fin M) : ℝ := -5 * sw c j
def wOutCross {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (j : Fin M) : ℝ := 5 * sw c j

lemma z1Cross_sub_zp_abs {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (j : Fin M) :
    |z1Cross c j - zp c j| = 1 := by
  unfold z1Cross; rw [show zp c j - sw c j - zp c j = -sw c j by ring, abs_neg, abs_sw]

lemma z2Cross_sub_zp_abs {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (j : Fin M) :
    |z2Cross c j - zp c j| = 1 := by
  unfold z2Cross; rw [show zp c j + sw c j - zp c j = sw c j by ring, abs_sw]

lemma z1Cross_ne_zp_self {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (j : Fin M) :
    z1Cross c j ≠ zp c j := by
  intro h; have := z1Cross_sub_zp_abs c j; rw [h, sub_self, abs_zero] at this; norm_num at this

lemma z2Cross_ne_zp_self {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (j : Fin M) :
    z2Cross c j ≠ zp c j := by
  intro h; have := z2Cross_sub_zp_abs c j; rw [h, sub_self, abs_zero] at this; norm_num at this

lemma z1Cross_ne_zp {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (j m : Fin M) :
    z1Cross c j ≠ zp c m := by
  by_cases hmj : m = j
  · subst hmj; exact z1Cross_ne_zp_self c m
  · intro heq
    have hsep := zp_sep c hmj
    have h1 := z1Cross_sub_zp_abs c j
    rw [heq] at h1; linarith only [hsep, h1]

lemma wInCross_abs {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (j : Fin M) :
    |wInCross c j| = 5 := by
  unfold wInCross; rw [abs_mul, abs_sw]; norm_num

lemma wOutCross_abs {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (j : Fin M) :
    |wOutCross c j| = 5 := by
  unfold wOutCross; rw [abs_mul, abs_sw]; norm_num

lemma wInCross_ne_zero {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (j : Fin M) :
    wInCross c j ≠ 0 := mul_ne_zero (by norm_num) (sw_ne_zero c j)

lemma wOutCross_ne_zero {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (j : Fin M) :
    wOutCross c j ≠ 0 := mul_ne_zero (by norm_num) (sw_ne_zero c j)

lemma zInterp_sub_zp_le {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (j : Fin M) (t : unitInterval) :
    |((1 - t.1) * z1Cross c j + t.1 * z2Cross c j) - zp c j| ≤ 1 := by
  unfold z1Cross z2Cross
  rw [show (1 - t.1) * (zp c j - sw c j) + t.1 * (zp c j + sw c j) - zp c j =
      (2 * t.1 - 1) * sw c j by ring, abs_mul, abs_sw, mul_one]
  exact abs_le.mpr ⟨by linarith [t.2.1], by linarith [t.2.2]⟩

lemma wInterp_abs_le {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (j : Fin M) (t : unitInterval) :
    |(1 - t.1) * wInCross c j + t.1 * wOutCross c j| ≤ 5 := by
  unfold wInCross wOutCross
  rw [show (1 - t.1) * (-5 * sw c j) + t.1 * (5 * sw c j) =
      5 * (2 * t.1 - 1) * sw c j by ring,
      abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5), abs_sw, mul_one]
  have : |2 * t.1 - 1| ≤ 1 := abs_le.mpr ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  linarith

def LinLoop {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool) (j : Fin M) :
    Path (x0 hM c) (x0 hM c) :=
  mkRectLoop hM c 0 0 (z1Cross c j) (wInCross c j) (z2Cross c j) (wInCross c j)
    (fun t => slice_X0_not_mem_range hM c j rfl
      (by rw [pt4_1]; nlinarith [t.2.1, t.2.2])
      (by rw [pt4_2, z1Cross_sub_zp_abs])
      (by rw [pt4_3, wInCross_abs])
      (Or.inr (by rw [pt4_2]; exact z1Cross_ne_zp_self c j))
      (Or.inr (by rw [pt4_3]; exact wInCross_ne_zero c j)))
    (fun t => slice_X0_not_mem_range hM c j rfl (by rw [pt4_1])
      (by rw [pt4_2]; exact zInterp_sub_zp_le c j t)
      (by rw [pt4_3]; rw [show (1 - t.1) * wInCross c j + t.1 * wInCross c j = wInCross c j by ring, wInCross_abs])
      (Or.inl (by rw [pt4_1]; norm_num))
      (Or.inl (by rw [pt4_1]; norm_num)))
    (fun t => slice_X0_not_mem_range hM c j rfl
      (by rw [pt4_1]; nlinarith [t.2.1, t.2.2])
      (by rw [pt4_2, z2Cross_sub_zp_abs])
      (by rw [pt4_3, wInCross_abs])
      (Or.inr (by rw [pt4_2]; exact z2Cross_ne_zp_self c j))
      (Or.inr (by rw [pt4_3]; exact wInCross_ne_zero c j)))

def LoutLoop {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool) (j : Fin M) :
    Path (x0 hM c) (x0 hM c) :=
  mkRectLoop hM c 0 0 (z1Cross c j) (wOutCross c j) (z2Cross c j) (wOutCross c j)
    (fun t => slice_X0_not_mem_range hM c j rfl
      (by rw [pt4_1]; nlinarith [t.2.1, t.2.2])
      (by rw [pt4_2, z1Cross_sub_zp_abs])
      (by rw [pt4_3, wOutCross_abs])
      (Or.inr (by rw [pt4_2]; exact z1Cross_ne_zp_self c j))
      (Or.inr (by rw [pt4_3]; exact wOutCross_ne_zero c j)))
    (fun t => slice_X0_not_mem_range hM c j rfl (by rw [pt4_1])
      (by rw [pt4_2]; exact zInterp_sub_zp_le c j t)
      (by rw [pt4_3]; rw [show (1 - t.1) * wOutCross c j + t.1 * wOutCross c j = wOutCross c j by ring, wOutCross_abs])
      (Or.inl (by rw [pt4_1]; norm_num))
      (Or.inl (by rw [pt4_1]; norm_num)))
    (fun t => slice_X0_not_mem_range hM c j rfl
      (by rw [pt4_1]; nlinarith [t.2.1, t.2.2])
      (by rw [pt4_2, z2Cross_sub_zp_abs])
      (by rw [pt4_3, wOutCross_abs])
      (Or.inr (by rw [pt4_2]; exact z2Cross_ne_zp_self c j))
      (Or.inr (by rw [pt4_3]; exact wOutCross_ne_zero c j)))

def gammaLoop {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool) (j : Fin M) :
    Path (x0 hM c) (x0 hM c) :=
  mkRectLoop hM c 0 (1 / 2) (z1Cross c j) (wInCross c j) (z1Cross c j) (wOutCross c j)
    (fun t => slice_X0_not_mem_range hM c j rfl
      (by rw [pt4_1]; nlinarith [t.2.1, t.2.2])
      (by rw [pt4_2, z1Cross_sub_zp_abs])
      (by rw [pt4_3, wInCross_abs])
      (Or.inr (by rw [pt4_2]; exact z1Cross_ne_zp_self c j))
      (Or.inr (by rw [pt4_3]; exact wInCross_ne_zero c j)))
    (fun t => slice_X0_not_mem_range hM c j rfl (by rw [pt4_1]; norm_num)
      (by rw [pt4_2]; rw [show (1 - t.1) * z1Cross c j + t.1 * z1Cross c j = z1Cross c j by ring, z1Cross_sub_zp_abs])
      (by rw [pt4_3]; exact wInterp_abs_le c j t)
      (Or.inl (by rw [pt4_1]; norm_num))
      (Or.inl (by rw [pt4_1]; norm_num)))
    (fun t => slice_X0_not_mem_range hM c j rfl
      (by rw [pt4_1]; nlinarith [t.2.1, t.2.2])
      (by rw [pt4_2, z1Cross_sub_zp_abs])
      (by rw [pt4_3, wOutCross_abs])
      (Or.inr (by rw [pt4_2]; exact z1Cross_ne_zp_self c j))
      (Or.inr (by rw [pt4_3]; exact wOutCross_ne_zero c j)))

def gammaPosLoop {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool) (j : Fin M) :
    Path (x0 hM c) (x0 hM c) :=
  mkRectLoop hM c 0 (1 / 2) (z1Cross c j) 5 (z1Cross c j) (-5)
    (fun t => slice_X0_not_mem_range hM c j rfl
      (by rw [pt4_1]; nlinarith [t.2.1, t.2.2])
      (by rw [pt4_2, z1Cross_sub_zp_abs])
      (by rw [pt4_3]; norm_num)
      (Or.inr (by rw [pt4_2]; exact z1Cross_ne_zp_self c j))
      (Or.inr (by rw [pt4_3]; norm_num)))
    (fun t => slice_X0_not_mem_range hM c j rfl (by rw [pt4_1]; norm_num)
      (by rw [pt4_2]; rw [show (1 - t.1) * z1Cross c j + t.1 * z1Cross c j = z1Cross c j by ring, z1Cross_sub_zp_abs])
      (by rw [pt4_3]; exact abs_le.mpr ⟨by linarith [t.2.1, t.2.2], by linarith [t.2.1, t.2.2]⟩)
      (Or.inl (by rw [pt4_1]; norm_num))
      (Or.inl (by rw [pt4_1]; norm_num)))
    (fun t => slice_X0_not_mem_range hM c j rfl
      (by rw [pt4_1]; nlinarith [t.2.1, t.2.2])
      (by rw [pt4_2, z1Cross_sub_zp_abs])
      (by rw [pt4_3]; norm_num)
      (Or.inr (by rw [pt4_2]; exact z1Cross_ne_zp_self c j))
      (Or.inr (by rw [pt4_3]; norm_num)))

-- Chain A: meridianLoop j.castSucc ~ LinLoop j
lemma meridian_castSucc_homotopic_Lin {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool)
    (j : Fin M) :
    Path.Homotopic.Quotient.mk (meridianLoop hM c j.castSucc) =
      Path.Homotopic.Quotient.mk (LinLoop hM c j) := by
  have hj_nn : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
  have hM_r : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hH_ge : 24 ≤ hSlope M := by unfold hSlope; linarith only [hM_r]
  -- Step A1: expand W from +-1/4 to +-1 at zv M j.castSucc
  have hA1 := mkRectLoop_homotopic hM c
    (fun _ => 0) (fun _ => 0)
    (fun _ => zv M j.castSucc) (fun τ => (1 - τ.1) * (1 / 4) + τ.1 * 1)
    (fun _ => zv M j.castSucc) (fun τ => -((1 - τ.1) * (1 / 4) + τ.1 * 1))
    continuous_const continuous_const continuous_const
    (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const))
    continuous_const
    ((((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)).neg)
    (fun τ _ => balloon_nonposX_disjoint hM c j.castSucc (s := 20 * (j.val : ℝ) + 3)
      (by change 20 * (j.val : ℝ) ≤ _; linarith) (by change _ ≤ 20 * (j.val : ℝ) + 3; linarith)
      (by linarith) (fun m => Or.inr (zv_ne_zp c j.castSucc m))
      (by rw [pt4_0]) (by rw [pt4_2]; rfl)
      (Or.inl (by rw [pt4_3]; linarith [τ.2.1, τ.2.2])))
    (fun _ _ => balloon_nonposX_disjoint hM c j.castSucc (s := 20 * (j.val : ℝ) + 3)
      (by change 20 * (j.val : ℝ) ≤ _; linarith) (by change _ ≤ 20 * (j.val : ℝ) + 3; linarith)
      (by linarith) (fun m => Or.inr (zv_ne_zp c j.castSucc m))
      (by rw [pt4_0]) (by rw [pt4_2]; unfold zv; change _ = hSlope M * (20 * (j.val : ℝ) + 3); dsimp; ring)
      (Or.inr (by rw [pt4_0, pt4_1]; norm_num)))
    (fun τ _ => balloon_nonposX_disjoint hM c j.castSucc (s := 20 * (j.val : ℝ) + 3)
      (by change 20 * (j.val : ℝ) ≤ _; linarith) (by change _ ≤ 20 * (j.val : ℝ) + 3; linarith)
      (by linarith) (fun m => Or.inr (zv_ne_zp c j.castSucc m))
      (by rw [pt4_0]) (by rw [pt4_2]; rfl)
      (Or.inl (by rw [pt4_3]; linarith [τ.2.1, τ.2.2])))
  -- Step A2: slide t_cur in [1, 7]
  let sA2 : unitInterval → ℝ := fun τ => 20 * (j.val : ℝ) + 2 + (1 + 6 * τ.1)
  have csA2 : Continuous sA2 :=
    continuous_const.add (continuous_const.add (continuous_const.mul continuous_subtype_val))
  have hA2 := mkRectLoop_homotopic hM c
    (fun τ => xS M (sA2 τ)) (fun _ => 0)
    (fun τ => hSlope M * sA2 τ) (fun τ => wS c (sA2 τ) + 1)
    (fun τ => hSlope M * sA2 τ) (fun τ => wS c (sA2 τ) - 1)
    ((xS_continuous M).comp csA2) continuous_const
    (continuous_const.mul csA2) (((wS_continuous c).comp csA2).add continuous_const)
    (continuous_const.mul csA2) (((wS_continuous c).comp csA2).sub continuous_const)
    (fun τ _ => outer_slide_disjoint hM c j (Or.inl ⟨by linarith [τ.2.1], by linarith [τ.2.2]⟩)
      rfl rfl (by rw [pt4_3]; dsimp only [sA2]; norm_num) (Or.inl (by rw [pt4_3]; dsimp only [sA2]; norm_num)))
    (fun τ t => outer_slide_disjoint hM c j (Or.inl ⟨by linarith [τ.2.1], by linarith [τ.2.2]⟩)
      rfl (by rw [pt4_2]; dsimp only [sA2]; ring)
      (by
        rw [pt4_3]; dsimp only [sA2]
        rw [show (1 - t.1) * (wS c (20 * (j.val : ℝ) + 2 + (1 + 6 * τ.1)) + 1) +
            t.1 * (wS c (20 * (j.val : ℝ) + 2 + (1 + 6 * τ.1)) - 1) -
            wS c (20 * (j.val : ℝ) + 2 + (1 + 6 * τ.1)) = 1 - 2 * t.1 by ring]
        exact abs_le.mpr ⟨by linarith [t.2.2], by linarith [t.2.1]⟩)
      (Or.inr rfl))
    (fun τ _ => outer_slide_disjoint hM c j (Or.inl ⟨by linarith [τ.2.1], by linarith [τ.2.2]⟩)
      rfl rfl (by rw [pt4_3]; dsimp only [sA2]; norm_num) (Or.inl (by rw [pt4_3]; dsimp only [sA2]; norm_num)))
  -- Step A3: pivot at t0 = 7 (s7 = 20*j + 9)
  let s7 : ℝ := 20 * (j.val : ℝ) + 2 + 7
  have hA3 := mkRectLoop_homotopic hM c
    (fun _ => xS M s7) (fun _ => 0)
    (fun τ => hSlope M * s7 - sw c j * τ.1) (fun τ => wS c s7 + (1 - τ.1))
    (fun τ => hSlope M * s7 + sw c j * τ.1) (fun τ => wS c s7 - (1 - τ.1))
    continuous_const continuous_const
    (continuous_const.sub (continuous_const.mul continuous_subtype_val))
    (continuous_const.add (continuous_const.sub continuous_subtype_val))
    (continuous_const.add (continuous_const.mul continuous_subtype_val))
    (continuous_const.sub (continuous_const.sub continuous_subtype_val))
    (fun τ _ => pivot_disjoint hM c j (Or.inl rfl) τ.2.1 τ.2.2 rfl
      (by
        rw [pt4_2, show hSlope M * s7 - sw c j * τ.1 - hSlope M * s7 = -(sw c j * τ.1) by ring,
            abs_neg, abs_mul, abs_sw, one_mul, abs_of_nonneg τ.2.1]
        exact τ.2.2)
      (by
        rw [pt4_3, show wS c s7 + (1 - τ.1) - wS c s7 = 1 - τ.1 by ring,
            abs_of_nonneg (by linarith [τ.2.2])]
        linarith [τ.2.1])
      (Or.inl (by
        rw [pt4_2, pt4_3]
        have hsq := sw_sq c j
        have heq : 10 * sw c j * (hSlope M * s7 - sw c j * τ.1 - hSlope M * s7) -
            hSlope M * (wS c s7 + (1 - τ.1) - wS c s7) =
            -(10 * (sw c j * sw c j) * τ.1 + hSlope M * (1 - τ.1)) := by ring
        rw [heq, hsq]; nlinarith only [τ.2.1, τ.2.2, hH_ge])))
    (fun τ t => pivot_disjoint hM c j (Or.inl rfl) τ.2.1 τ.2.2 rfl
      (by
        rw [pt4_2, show (1 - t.1) * (hSlope M * s7 - sw c j * τ.1) +
            t.1 * (hSlope M * s7 + sw c j * τ.1) - hSlope M * s7 =
            (2 * t.1 - 1) * sw c j * τ.1 by ring,
            abs_mul, abs_mul, abs_sw, mul_one, abs_of_nonneg τ.2.1]
        have : |2 * t.1 - 1| ≤ 1 := abs_le.mpr ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
        exact mul_le_one₀ this τ.2.1 τ.2.2)
      (by
        rw [pt4_3, show (1 - t.1) * (wS c s7 + (1 - τ.1)) +
            t.1 * (wS c s7 - (1 - τ.1)) - wS c s7 =
            (1 - 2 * t.1) * (1 - τ.1) by ring,
            abs_mul, abs_of_nonneg (show 0 ≤ 1 - τ.1 by linarith [τ.2.2])]
        have : |1 - 2 * t.1| ≤ 1 := abs_le.mpr ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
        exact mul_le_one₀ this (by linarith [τ.2.2]) (by linarith [τ.2.1]))
      (by
        by_cases ht12 : t.1 = 1 / 2
        · right; refine ⟨rfl, ?_⟩
          rw [pt4_2, ht12]; ring
        · left
          rw [pt4_2, pt4_3]
          have hsq := sw_sq c j
          have heq : 10 * sw c j * ((1 - t.1) * (hSlope M * s7 - sw c j * τ.1) +
                t.1 * (hSlope M * s7 + sw c j * τ.1) - hSlope M * s7) -
              hSlope M * ((1 - t.1) * (wS c s7 + (1 - τ.1)) +
                t.1 * (wS c s7 - (1 - τ.1)) - wS c s7) =
              (2 * t.1 - 1) * (10 * (sw c j * sw c j) * τ.1 + hSlope M * (1 - τ.1)) := by ring
          rw [heq, hsq]
          exact mul_ne_zero (by intro h0; apply ht12; linarith)
            (by nlinarith only [τ.2.1, τ.2.2, hH_ge])))
    (fun τ _ => pivot_disjoint hM c j (Or.inl rfl) τ.2.1 τ.2.2 rfl
      (by
        rw [pt4_2, show hSlope M * s7 + sw c j * τ.1 - hSlope M * s7 = sw c j * τ.1 by ring,
            abs_mul, abs_sw, one_mul, abs_of_nonneg τ.2.1]
        exact τ.2.2)
      (by
        rw [pt4_3, show wS c s7 - (1 - τ.1) - wS c s7 = -(1 - τ.1) by ring,
            abs_neg, abs_of_nonneg (by linarith [τ.2.2])]
        linarith [τ.2.1])
      (Or.inl (by
        rw [pt4_2, pt4_3]
        have hsq := sw_sq c j
        have heq : 10 * sw c j * (hSlope M * s7 + sw c j * τ.1 - hSlope M * s7) -
            hSlope M * (wS c s7 - (1 - τ.1) - wS c s7) =
            10 * (sw c j * sw c j) * τ.1 + hSlope M * (1 - τ.1) := by ring
        rw [heq, hsq]; nlinarith only [τ.2.1, τ.2.2, hH_ge])))
  -- Step A4: inner W-slide t_cur in [7, 19/2]
  let sA4 : unitInterval → ℝ := fun τ => 20 * (j.val : ℝ) + 2 + (7 + (5 / 2) * τ.1)
  have csA4 : Continuous sA4 :=
    continuous_const.add (continuous_const.add (continuous_const.mul continuous_subtype_val))
  have hA4 := mkRectLoop_homotopic hM c
    (fun τ => xS M (sA4 τ)) (fun _ => 0)
    (fun τ => zS c (sA4 τ) - sw c j) (fun τ => wS c (sA4 τ))
    (fun τ => zS c (sA4 τ) + sw c j) (fun τ => wS c (sA4 τ))
    ((xS_continuous M).comp csA4) continuous_const
    (((zS_continuous c).comp csA4).sub continuous_const) ((wS_continuous c).comp csA4)
    (((zS_continuous c).comp csA4).add continuous_const) ((wS_continuous c).comp csA4)
    (fun τ _ => inner_wslide_disjoint hM c j (Or.inl ⟨by linarith [τ.2.1], by linarith [τ.2.2]⟩)
      rfl (by rw [pt4_2, show zS c (sA4 τ) - sw c j - zS c (sA4 τ) = -sw c j by ring, abs_neg, abs_sw])
      rfl (Or.inl (by rw [pt4_2]; intro h; exact sw_ne_zero c j (by linarith))))
    (fun τ t => inner_wslide_disjoint hM c j (Or.inl ⟨by linarith [τ.2.1], by linarith [τ.2.2]⟩)
      rfl
      (by
        rw [pt4_2, show (1 - t.1) * (zS c (sA4 τ) - sw c j) + t.1 * (zS c (sA4 τ) + sw c j) -
            zS c (sA4 τ) = (2 * t.1 - 1) * sw c j by ring, abs_mul, abs_sw, mul_one]
        exact abs_le.mpr ⟨by linarith [t.2.1], by linarith [t.2.2]⟩)
      (by rw [pt4_3]; ring)
      (Or.inr rfl))
    (fun τ _ => inner_wslide_disjoint hM c j (Or.inl ⟨by linarith [τ.2.1], by linarith [τ.2.2]⟩)
      rfl (by rw [pt4_2, show zS c (sA4 τ) + sw c j - zS c (sA4 τ) = sw c j by ring, abs_sw])
      rfl (Or.inl (by rw [pt4_2]; intro h; exact sw_ne_zero c j (by linarith))))
  -- Connect endpoints via mkRectLoop_eq!
  obtain ⟨_, _, hx_s0, _, hw_s0, _⟩ :=
    balloon_interval_props hM c j.castSucc (s := 20 * (j.val : ℝ) + 3)
      (by change 20 * (j.val : ℝ) ≤ _; linarith) (by change _ ≤ 20 * (j.val : ℝ) + 4; linarith)
      (by linarith)
  have hz_s7 : zS c s7 = hSlope M * s7 := by
    rw [zS_eq_single c j s7 (by dsimp only [s7]; unfold tj; norm_num)
      (by dsimp only [s7]; unfold tj; norm_num),
      termZ_zero c j s7 (Or.inl (by dsimp only [s7]; unfold tj; norm_num)), add_zero]
  let s95 : ℝ := 20 * (j.val : ℝ) + 2 + 19 / 2
  have htj95 : tj j s95 = 19 / 2 := by dsimp only [s95]; unfold tj; ring
  have hx_s95 : xS M s95 = 0 := by
    rw [xS_eq_termX j s95 (by linarith) (by linarith)]; unfold termX; rw [htj95]
    rw [bump_eq_zero_of_ge (by norm_num) (by norm_num : (46/5 : ℝ) ≤ 19/2),
        bump_eq_zero_of_le (by norm_num) (by norm_num : (19/2 : ℝ) ≤ 54/5),
        bump_eq_zero_of_ge (by norm_num) (by norm_num : (71/10 : ℝ) ≤ 19/2),
        bump_eq_zero_of_le (by norm_num) (by norm_num : (19/2 : ℝ) ≤ 129/10)]; ring
  have hz_s95 : zS c s95 = zp c j := by
    rw [zS_eq_single c j s95 (by linarith) (by linarith)]; unfold termZ; rw [htj95]
    rw [bump_eq_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; ring
  have hw_s95 : wS c s95 = wInCross c j := by
    rw [wS_eq_termW c j s95 (by linarith) (by linarith)]; unfold termW; rw [htj95]
    rw [bump_eq_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; unfold wInCross; ring
  unfold meridianLoop LinLoop
  rw [mkRectLoop_homotopic_step hM c hA1 rfl rfl rfl (by change (1 / 4 : ℝ) = (1 - 0) * (1 / 4) + 0 * 1; norm_num)
      rfl (by change -(1 / 4 : ℝ) = -((1 - 0) * (1 / 4) + 0 * 1); norm_num)]
  have hsA2_0 : sA2 0 = 20 * (j.val : ℝ) + 3 := by
    dsimp only [sA2]; change 20 * (j.val : ℝ) + 2 + (1 + 6 * (0 : ℝ)) = _; ring
  rw [mkRectLoop_homotopic_step hM c hA2
      (by rw [hsA2_0, hx_s0])
      rfl
      (by rw [hsA2_0]; rfl)
      (by rw [hsA2_0, hw_s0]; change (1 - (1 : ℝ)) * (1 / 4) + 1 * 1 = 0 + 1; norm_num)
      (by rw [hsA2_0]; rfl)
      (by rw [hsA2_0, hw_s0]; change -((1 - (1 : ℝ)) * (1 / 4) + 1 * 1) = 0 - 1; norm_num)]
  have hsA2_1 : sA2 1 = s7 := by dsimp only [sA2, s7]; change 20 * (j.val : ℝ) + 2 + (1 + 6 * (1 : ℝ)) = _; ring
  rw [mkRectLoop_homotopic_step hM c hA3
      (by rw [hsA2_1]) rfl
      (by rw [hsA2_1]; change hSlope M * s7 = hSlope M * s7 - sw c j * 0; ring)
      (by rw [hsA2_1]; change wS c s7 + 1 = wS c s7 + (1 - 0); ring)
      (by rw [hsA2_1]; change hSlope M * s7 = hSlope M * s7 + sw c j * 0; ring)
      (by rw [hsA2_1]; change wS c s7 - 1 = wS c s7 - (1 - 0); ring)]
  have hsA4_0 : sA4 0 = s7 := by dsimp only [sA4, s7]; change 20 * (j.val : ℝ) + 2 + (7 + (5 / 2) * (0 : ℝ)) = _; ring
  rw [mkRectLoop_homotopic_step hM c hA4
      (by rw [hsA4_0]) rfl
      (by rw [hsA4_0, hz_s7]; change hSlope M * s7 - sw c j * 1 = _; ring)
      (by rw [hsA4_0]; change wS c s7 + (1 - 1) = _; ring)
      (by rw [hsA4_0, hz_s7]; change hSlope M * s7 + sw c j * 1 = _; ring)
      (by rw [hsA4_0]; change wS c s7 - (1 - 1) = _; ring)]
  have hsA4_1 : sA4 1 = s95 := by dsimp only [sA4, s95]; change 20 * (j.val : ℝ) + 2 + (7 + (5 / 2) * (1 : ℝ)) = _; ring
  congr 1
  exact mkRectLoop_eq hM c
    (by rw [hsA4_1, hx_s95]) rfl (by unfold z1Cross; rw [hsA4_1, hz_s95]) (by rw [hsA4_1, hw_s95])
    (by unfold z2Cross; rw [hsA4_1, hz_s95]) (by rw [hsA4_1, hw_s95]) _ _ _ _ _ _

-- Helper: hSlope M * (20 * (j + 1)) != zp c m
lemma s18_ne_zp {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (j m : Fin M) :
    hSlope M * (20 * ((j.val : ℝ) + 1)) ≠ zp c m := by
  unfold zp
  have hH_pos : 0 < hSlope M := by unfold hSlope; positivity
  have hm_pos : 0 < 4 * ((m.val : ℝ) + 1) := by positivity
  have hm_lt : 4 * ((m.val : ℝ) + 1) < hSlope M := by
    unfold hSlope
    have : (m.val : ℝ) < (M : ℝ) := by exact_mod_cast m.isLt
    linarith
  by_cases hle : j.val + 1 ≤ (c m).1.val
  · have h1 : (j.val : ℝ) + 1 ≤ (((c m).1.val : ℕ) : ℝ) := by exact_mod_cast hle
    intro heq; nlinarith
  · have h1 : (((c m).1.val : ℕ) : ℝ) ≤ (j.val : ℝ) := by
      exact_mod_cast (Nat.le_of_lt_succ (lt_of_not_ge hle))
    intro heq; nlinarith

-- Chain B: meridianLoop j.succ ~ LoutLoop j
lemma meridian_succ_homotopic_Lout {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool)
    (j : Fin M) :
    Path.Homotopic.Quotient.mk (meridianLoop hM c j.succ) =
      Path.Homotopic.Quotient.mk (LoutLoop hM c j) := by
  have hj_nn : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
  have hM_r : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hH_ge : 24 ≤ hSlope M := by unfold hSlope; linarith only [hM_r]
  have hjs_val : ((j.succ.val : ℕ) : ℝ) = (j.val : ℝ) + 1 := by
    change ((j.val + 1 : ℕ) : ℝ) = _; push_cast; ring
  -- Step B1: shift X0: 0 -> -1/2 and W: +-1/4 -> +-1 at zv M j.succ
  have hB1 := mkRectLoop_homotopic hM c
    (fun τ => -(1 / 2) * τ.1) (fun _ => 0)
    (fun _ => zv M j.succ) (fun τ => (1 - τ.1) * (1 / 4) + τ.1 * 1)
    (fun _ => zv M j.succ) (fun τ => -((1 - τ.1) * (1 / 4) + τ.1 * 1))
    (continuous_const.mul continuous_subtype_val) continuous_const continuous_const
    (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const))
    continuous_const
    ((((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)).neg)
    (fun τ _ => balloon_nonposX_disjoint hM c j.succ (s := 20 * (j.succ.val : ℝ) + 3)
      (by linarith) (by linarith) (by rw [hjs_val]; linarith)
      (fun m => Or.inr (zv_ne_zp c j.succ m))
      (by rw [pt4_0]; linarith [τ.2.1]) (by rw [pt4_2]; rfl)
      (Or.inl (by rw [pt4_3]; linarith [τ.2.1, τ.2.2])))
    (fun τ _ => balloon_nonposX_disjoint hM c j.succ (s := 20 * (j.succ.val : ℝ) + 3)
      (by linarith) (by linarith) (by rw [hjs_val]; linarith)
      (fun m => Or.inr (zv_ne_zp c j.succ m))
      (by rw [pt4_0]; linarith [τ.2.1]) (by rw [pt4_2]; unfold zv; ring)
      (Or.inr (by rw [pt4_0, pt4_1]; nlinarith [τ.2.1, τ.2.2])))
    (fun τ _ => balloon_nonposX_disjoint hM c j.succ (s := 20 * (j.succ.val : ℝ) + 3)
      (by linarith) (by linarith) (by rw [hjs_val]; linarith)
      (fun m => Or.inr (zv_ne_zp c j.succ m))
      (by rw [pt4_0]; linarith [τ.2.1]) (by rw [pt4_2]; rfl)
      (Or.inl (by rw [pt4_3]; linarith [τ.2.1, τ.2.2])))
  -- Step B2: at X0 = -1/2, slide s from 20*(j+1) + 3 down to 20*(j+1)
  let sB2 : unitInterval → ℝ := fun τ => 20 * ((j.val : ℝ) + 1) + 3 * (1 - τ.1)
  have csB2 : Continuous sB2 :=
    continuous_const.add (continuous_const.mul (continuous_const.sub continuous_subtype_val))
  have hB2 := mkRectLoop_homotopic hM c
    (fun _ => -(1 / 2)) (fun _ => 0)
    (fun τ => hSlope M * sB2 τ) (fun _ => 1)
    (fun τ => hSlope M * sB2 τ) (fun _ => -1)
    continuous_const continuous_const
    (continuous_const.mul csB2) continuous_const
    (continuous_const.mul csB2) continuous_const
    (fun τ _ => balloon_nonposX_disjoint hM c j.succ (s := sB2 τ)
      (by rw [hjs_val]; dsimp only [sB2]; linarith [τ.2.2])
      (by rw [hjs_val]; dsimp only [sB2]; linarith [τ.2.1])
      (by dsimp only [sB2]; linarith [τ.2.2])
      (fun _ => Or.inl rfl) (by rw [pt4_0]; norm_num) rfl (Or.inl (by rw [pt4_3]; norm_num)))
    (fun τ _ => balloon_nonposX_disjoint hM c j.succ (s := sB2 τ)
      (by rw [hjs_val]; dsimp only [sB2]; linarith [τ.2.2])
      (by rw [hjs_val]; dsimp only [sB2]; linarith [τ.2.1])
      (by dsimp only [sB2]; linarith [τ.2.2])
      (fun _ => Or.inl rfl) (by rw [pt4_0]; norm_num) (by rw [pt4_2]; ring)
      (Or.inr (by rw [pt4_0, pt4_1]; norm_num)))
    (fun τ _ => balloon_nonposX_disjoint hM c j.succ (s := sB2 τ)
      (by rw [hjs_val]; dsimp only [sB2]; linarith [τ.2.2])
      (by rw [hjs_val]; dsimp only [sB2]; linarith [τ.2.1])
      (by dsimp only [sB2]; linarith [τ.2.2])
      (fun _ => Or.inl rfl) (by rw [pt4_0]; norm_num) rfl (Or.inl (by rw [pt4_3]; norm_num)))
  -- Step B3: at s18 = 20*(j+1), shift X0: -1/2 -> 0
  let s18 : ℝ := 20 * ((j.val : ℝ) + 1)
  have hB3 := mkRectLoop_homotopic hM c
    (fun τ => -(1 / 2) * (1 - τ.1)) (fun _ => 0)
    (fun _ => hSlope M * s18) (fun _ => 1)
    (fun _ => hSlope M * s18) (fun _ => -1)
    (continuous_const.mul (continuous_const.sub continuous_subtype_val)) continuous_const
    continuous_const continuous_const continuous_const continuous_const
    (fun τ _ => balloon_nonposX_disjoint hM c j.succ (s := s18)
      (by rw [hjs_val])
      (by rw [hjs_val]; dsimp only [s18]; linarith)
      (by dsimp only [s18]; linarith)
      (fun m => Or.inr (s18_ne_zp c j m))
      (by rw [pt4_0]; linarith [τ.2.2]) rfl (Or.inl (by rw [pt4_3]; norm_num)))
    (fun τ _ => balloon_nonposX_disjoint hM c j.succ (s := s18)
      (by rw [hjs_val])
      (by rw [hjs_val]; dsimp only [s18]; linarith)
      (by dsimp only [s18]; linarith)
      (fun m => Or.inr (s18_ne_zp c j m))
      (by rw [pt4_0]; linarith [τ.2.2]) (by rw [pt4_2]; ring)
      (Or.inr (by rw [pt4_0, pt4_1]; nlinarith [τ.2.1, τ.2.2])))
    (fun τ _ => balloon_nonposX_disjoint hM c j.succ (s := s18)
      (by rw [hjs_val])
      (by rw [hjs_val]; dsimp only [s18]; linarith)
      (by dsimp only [s18]; linarith)
      (fun m => Or.inr (s18_ne_zp c j m))
      (by rw [pt4_0]; linarith [τ.2.2]) rfl (Or.inl (by rw [pt4_3]; norm_num)))
  -- Step B4: outer slide t_cur in [13, 18]
  let sB4 : unitInterval → ℝ := fun τ => 20 * (j.val : ℝ) + 2 + (18 - 5 * τ.1)
  have csB4 : Continuous sB4 :=
    continuous_const.add (continuous_const.sub (continuous_const.mul continuous_subtype_val))
  have hB4 := mkRectLoop_homotopic hM c
    (fun τ => xS M (sB4 τ)) (fun _ => 0)
    (fun τ => hSlope M * sB4 τ) (fun τ => wS c (sB4 τ) + 1)
    (fun τ => hSlope M * sB4 τ) (fun τ => wS c (sB4 τ) - 1)
    ((xS_continuous M).comp csB4) continuous_const
    (continuous_const.mul csB4) (((wS_continuous c).comp csB4).add continuous_const)
    (continuous_const.mul csB4) (((wS_continuous c).comp csB4).sub continuous_const)
    (fun τ _ => outer_slide_disjoint hM c j (Or.inr ⟨by linarith [τ.2.2], by linarith [τ.2.1]⟩)
      rfl rfl (by rw [pt4_3]; dsimp only [sB4]; norm_num) (Or.inl (by rw [pt4_3]; dsimp only [sB4]; norm_num)))
    (fun τ t => outer_slide_disjoint hM c j (Or.inr ⟨by linarith [τ.2.2], by linarith [τ.2.1]⟩)
      rfl (by rw [pt4_2]; dsimp only [sB4]; ring)
      (by
        rw [pt4_3]; dsimp only [sB4]
        rw [show (1 - t.1) * (wS c (20 * (j.val : ℝ) + 2 + (18 - 5 * τ.1)) + 1) +
            t.1 * (wS c (20 * (j.val : ℝ) + 2 + (18 - 5 * τ.1)) - 1) -
            wS c (20 * (j.val : ℝ) + 2 + (18 - 5 * τ.1)) = 1 - 2 * t.1 by ring]
        exact abs_le.mpr ⟨by linarith [t.2.2], by linarith [t.2.1]⟩)
      (Or.inr rfl))
    (fun τ _ => outer_slide_disjoint hM c j (Or.inr ⟨by linarith [τ.2.2], by linarith [τ.2.1]⟩)
      rfl rfl (by rw [pt4_3]; dsimp only [sB4]; norm_num) (Or.inl (by rw [pt4_3]; dsimp only [sB4]; norm_num)))
  -- Step B5: pivot at t0 = 13 (s13 = 20*j + 15)
  let s13 : ℝ := 20 * (j.val : ℝ) + 2 + 13
  have hB5 := mkRectLoop_homotopic hM c
    (fun _ => xS M s13) (fun _ => 0)
    (fun τ => hSlope M * s13 - sw c j * τ.1) (fun τ => wS c s13 + (1 - τ.1))
    (fun τ => hSlope M * s13 + sw c j * τ.1) (fun τ => wS c s13 - (1 - τ.1))
    continuous_const continuous_const
    (continuous_const.sub (continuous_const.mul continuous_subtype_val))
    (continuous_const.add (continuous_const.sub continuous_subtype_val))
    (continuous_const.add (continuous_const.mul continuous_subtype_val))
    (continuous_const.sub (continuous_const.sub continuous_subtype_val))
    (fun τ _ => pivot_disjoint hM c j (Or.inr rfl) τ.2.1 τ.2.2 rfl
      (by
        rw [pt4_2, show hSlope M * s13 - sw c j * τ.1 - hSlope M * s13 = -(sw c j * τ.1) by ring,
            abs_neg, abs_mul, abs_sw, one_mul, abs_of_nonneg τ.2.1]
        exact τ.2.2)
      (by
        rw [pt4_3, show wS c s13 + (1 - τ.1) - wS c s13 = 1 - τ.1 by ring,
            abs_of_nonneg (by linarith [τ.2.2])]
        linarith [τ.2.1])
      (Or.inl (by
        rw [pt4_2, pt4_3]
        have hsq := sw_sq c j
        have heq : 10 * sw c j * (hSlope M * s13 - sw c j * τ.1 - hSlope M * s13) -
            hSlope M * (wS c s13 + (1 - τ.1) - wS c s13) =
            -(10 * (sw c j * sw c j) * τ.1 + hSlope M * (1 - τ.1)) := by ring
        rw [heq, hsq]; nlinarith only [τ.2.1, τ.2.2, hH_ge])))
    (fun τ t => pivot_disjoint hM c j (Or.inr rfl) τ.2.1 τ.2.2 rfl
      (by
        rw [pt4_2, show (1 - t.1) * (hSlope M * s13 - sw c j * τ.1) +
            t.1 * (hSlope M * s13 + sw c j * τ.1) - hSlope M * s13 =
            (2 * t.1 - 1) * sw c j * τ.1 by ring,
            abs_mul, abs_mul, abs_sw, mul_one, abs_of_nonneg τ.2.1]
        have : |2 * t.1 - 1| ≤ 1 := abs_le.mpr ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
        exact mul_le_one₀ this τ.2.1 τ.2.2)
      (by
        rw [pt4_3, show (1 - t.1) * (wS c s13 + (1 - τ.1)) +
            t.1 * (wS c s13 - (1 - τ.1)) - wS c s13 =
            (1 - 2 * t.1) * (1 - τ.1) by ring,
            abs_mul, abs_of_nonneg (show 0 ≤ 1 - τ.1 by linarith [τ.2.2])]
        have : |1 - 2 * t.1| ≤ 1 := abs_le.mpr ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
        exact mul_le_one₀ this (by linarith [τ.2.2]) (by linarith [τ.2.1]))
      (by
        by_cases ht12 : t.1 = 1 / 2
        · right; refine ⟨rfl, ?_⟩
          rw [pt4_2, ht12]; ring
        · left
          rw [pt4_2, pt4_3]
          have hsq := sw_sq c j
          have heq : 10 * sw c j * ((1 - t.1) * (hSlope M * s13 - sw c j * τ.1) +
                t.1 * (hSlope M * s13 + sw c j * τ.1) - hSlope M * s13) -
              hSlope M * ((1 - t.1) * (wS c s13 + (1 - τ.1)) +
                t.1 * (wS c s13 - (1 - τ.1)) - wS c s13) =
              (2 * t.1 - 1) * (10 * (sw c j * sw c j) * τ.1 + hSlope M * (1 - τ.1)) := by ring
          rw [heq, hsq]
          exact mul_ne_zero (by intro h0; apply ht12; linarith)
            (by nlinarith only [τ.2.1, τ.2.2, hH_ge])))
    (fun τ _ => pivot_disjoint hM c j (Or.inr rfl) τ.2.1 τ.2.2 rfl
      (by
        rw [pt4_2, show hSlope M * s13 + sw c j * τ.1 - hSlope M * s13 = sw c j * τ.1 by ring,
            abs_mul, abs_sw, one_mul, abs_of_nonneg τ.2.1]
        exact τ.2.2)
      (by
        rw [pt4_3, show wS c s13 - (1 - τ.1) - wS c s13 = -(1 - τ.1) by ring,
            abs_neg, abs_of_nonneg (by linarith [τ.2.2])]
        linarith [τ.2.1])
      (Or.inl (by
        rw [pt4_2, pt4_3]
        have hsq := sw_sq c j
        have heq : 10 * sw c j * (hSlope M * s13 + sw c j * τ.1 - hSlope M * s13) -
            hSlope M * (wS c s13 - (1 - τ.1) - wS c s13) =
            10 * (sw c j * sw c j) * τ.1 + hSlope M * (1 - τ.1) := by ring
        rw [heq, hsq]; nlinarith only [τ.2.1, τ.2.2, hH_ge])))
  -- Step B6: inner W-slide t_cur in [21/2, 13]
  let sB6 : unitInterval → ℝ := fun τ => 20 * (j.val : ℝ) + 2 + (13 - (5 / 2) * τ.1)
  have csB6 : Continuous sB6 :=
    continuous_const.add (continuous_const.sub (continuous_const.mul continuous_subtype_val))
  have hB6 := mkRectLoop_homotopic hM c
    (fun τ => xS M (sB6 τ)) (fun _ => 0)
    (fun τ => zS c (sB6 τ) - sw c j) (fun τ => wS c (sB6 τ))
    (fun τ => zS c (sB6 τ) + sw c j) (fun τ => wS c (sB6 τ))
    ((xS_continuous M).comp csB6) continuous_const
    (((zS_continuous c).comp csB6).sub continuous_const) ((wS_continuous c).comp csB6)
    (((zS_continuous c).comp csB6).add continuous_const) ((wS_continuous c).comp csB6)
    (fun τ _ => inner_wslide_disjoint hM c j (Or.inr ⟨by linarith [τ.2.2], by linarith [τ.2.1]⟩)
      rfl (by rw [pt4_2, show zS c (sB6 τ) - sw c j - zS c (sB6 τ) = -sw c j by ring, abs_neg, abs_sw])
      rfl (Or.inl (by rw [pt4_2]; intro h; exact sw_ne_zero c j (by linarith))))
    (fun τ t => inner_wslide_disjoint hM c j (Or.inr ⟨by linarith [τ.2.2], by linarith [τ.2.1]⟩)
      rfl
      (by
        rw [pt4_2, show (1 - t.1) * (zS c (sB6 τ) - sw c j) + t.1 * (zS c (sB6 τ) + sw c j) -
            zS c (sB6 τ) = (2 * t.1 - 1) * sw c j by ring, abs_mul, abs_sw, mul_one]
        exact abs_le.mpr ⟨by linarith [t.2.1], by linarith [t.2.2]⟩)
      (by rw [pt4_3]; ring)
      (Or.inr rfl))
    (fun τ _ => inner_wslide_disjoint hM c j (Or.inr ⟨by linarith [τ.2.2], by linarith [τ.2.1]⟩)
      rfl (by rw [pt4_2, show zS c (sB6 τ) + sw c j - zS c (sB6 τ) = sw c j by ring, abs_sw])
      rfl (Or.inl (by rw [pt4_2]; intro h; exact sw_ne_zero c j (by linarith))))
  -- Connect endpoints via mkRectLoop_eq!
  obtain ⟨_, _, hx_s18, _, hw_s18, _⟩ :=
    balloon_interval_props hM c j.succ (s := s18)
      (by rw [hjs_val])
      (by rw [hjs_val]; dsimp only [s18]; linarith)
      (by dsimp only [s18]; linarith)
  have hz_s13 : zS c s13 = hSlope M * s13 := by
    rw [zS_eq_single c j s13 (by dsimp only [s13]; unfold tj; norm_num)
      (by dsimp only [s13]; unfold tj; norm_num),
      termZ_zero c j s13 (Or.inr (by dsimp only [s13]; unfold tj; norm_num)), add_zero]
  let s105 : ℝ := 20 * (j.val : ℝ) + 2 + 21 / 2
  have htj105 : tj j s105 = 21 / 2 := by dsimp only [s105]; unfold tj; ring
  have hx_s105 : xS M s105 = 0 := by
    rw [xS_eq_termX j s105 (by linarith) (by linarith)]; unfold termX; rw [htj105]
    rw [bump_eq_zero_of_ge (by norm_num) (by norm_num : (46/5 : ℝ) ≤ 21/2),
        bump_eq_zero_of_le (by norm_num) (by norm_num : (21/2 : ℝ) ≤ 54/5),
        bump_eq_zero_of_ge (by norm_num) (by norm_num : (71/10 : ℝ) ≤ 21/2),
        bump_eq_zero_of_le (by norm_num) (by norm_num : (21/2 : ℝ) ≤ 129/10)]; ring
  have hz_s105 : zS c s105 = zp c j := by
    rw [zS_eq_single c j s105 (by linarith) (by linarith)]; unfold termZ; rw [htj105]
    rw [bump_eq_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; ring
  have hw_s105 : wS c s105 = wOutCross c j := by
    rw [wS_eq_termW c j s105 (by linarith) (by linarith)]; unfold termW; rw [htj105]
    rw [bump_eq_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; unfold wOutCross; ring
  unfold meridianLoop LoutLoop
  rw [mkRectLoop_homotopic_step hM c hB1
      (by change (0 : ℝ) = -(1 / 2) * 0; norm_num) rfl rfl
      (by change (1 / 4 : ℝ) = (1 - 0) * (1 / 4) + 0 * 1; norm_num) rfl
      (by change -(1 / 4 : ℝ) = -((1 - 0) * (1 / 4) + 0 * 1); norm_num)]
  rw [mkRectLoop_homotopic_step hM c hB2
      (by change -(1 / 2 : ℝ) * 1 = -(1 / 2); norm_num) rfl
      (by unfold zv; rw [hjs_val]; dsimp only [sB2]; change _ = hSlope M * (20 * ((j.val : ℝ) + 1) + 3 * (1 - 0)); ring)
      (by change (1 - (1 : ℝ)) * (1 / 4) + 1 * 1 = 1; norm_num)
      (by unfold zv; rw [hjs_val]; dsimp only [sB2]; change _ = hSlope M * (20 * ((j.val : ℝ) + 1) + 3 * (1 - 0)); ring)
      (by change -((1 - (1 : ℝ)) * (1 / 4) + 1 * 1) = -1; norm_num)]
  rw [mkRectLoop_homotopic_step hM c hB3
      (by change -(1 / 2 : ℝ) = -(1 / 2) * (1 - 0); norm_num) rfl
      (by dsimp only [sB2, s18]; change hSlope M * (20 * ((j.val : ℝ) + 1) + 3 * (1 - 1)) = _; ring)
      rfl
      (by dsimp only [sB2, s18]; change hSlope M * (20 * ((j.val : ℝ) + 1) + 3 * (1 - 1)) = _; ring)
      rfl]
  have hsB4_0 : sB4 0 = s18 := by dsimp only [sB4, s18]; change 20 * (j.val : ℝ) + 2 + (18 - 5 * (0 : ℝ)) = _; ring
  rw [mkRectLoop_homotopic_step hM c hB4
      (by rw [hsB4_0, hx_s18]; change -(1 / 2 : ℝ) * (1 - 1) = 0; norm_num) rfl
      (by rw [hsB4_0])
      (by rw [hsB4_0, hw_s18]; norm_num)
      (by rw [hsB4_0])
      (by rw [hsB4_0, hw_s18]; norm_num)]
  have hsB4_1 : sB4 1 = s13 := by dsimp only [sB4, s13]; change 20 * (j.val : ℝ) + 2 + (18 - 5 * (1 : ℝ)) = _; ring
  rw [mkRectLoop_homotopic_step hM c hB5
      (by rw [hsB4_1]) rfl
      (by rw [hsB4_1]; change hSlope M * s13 = hSlope M * s13 - sw c j * 0; ring)
      (by rw [hsB4_1]; change wS c s13 + 1 = wS c s13 + (1 - 0); ring)
      (by rw [hsB4_1]; change hSlope M * s13 = hSlope M * s13 + sw c j * 0; ring)
      (by rw [hsB4_1]; change wS c s13 - 1 = wS c s13 - (1 - 0); ring)]
  have hsB6_0 : sB6 0 = s13 := by dsimp only [sB6, s13]; change 20 * (j.val : ℝ) + 2 + (13 - (5 / 2) * (0 : ℝ)) = _; ring
  rw [mkRectLoop_homotopic_step hM c hB6
      (by rw [hsB6_0]) rfl
      (by rw [hsB6_0, hz_s13]; change hSlope M * s13 - sw c j * 1 = _; ring)
      (by rw [hsB6_0]; change wS c s13 + (1 - 1) = _; ring)
      (by rw [hsB6_0, hz_s13]; change hSlope M * s13 + sw c j * 1 = _; ring)
      (by rw [hsB6_0]; change wS c s13 - (1 - 1) = _; ring)]
  have hsB6_1 : sB6 1 = s105 := by dsimp only [sB6, s105]; change 20 * (j.val : ℝ) + 2 + (13 - (5 / 2) * (1 : ℝ)) = _; ring
  congr 1
  exact mkRectLoop_eq hM c
    (by rw [hsB6_1, hx_s105]) rfl (by unfold z1Cross; rw [hsB6_1, hz_s105]) (by rw [hsB6_1, hw_s105])
    (by unfold z2Cross; rw [hsB6_1, hz_s105]) (by rw [hsB6_1, hw_s105]) _ _ _ _ _ _

-- Chain C: meridianLoop (c j).1 ~ gammaPosLoop j
lemma meridian_color_homotopic_gammaPos {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool)
    (j : Fin M) :
    Path.Homotopic.Quotient.mk (meridianLoop hM c (c j).1) =
      Path.Homotopic.Quotient.mk (gammaPosLoop hM c j) := by
  let v := (c j).1
  have hv_nn : (0 : ℝ) ≤ (v.val : ℝ) := Nat.cast_nonneg _
  have hH_pos : 0 < hSlope M := by unfold hSlope; positivity
  let s1 : ℝ := z1Cross c j / hSlope M
  have hj_pos : 1 ≤ ((j.val : ℝ) + 1) := by have : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _; linarith
  have hj_lt : 4 * ((j.val : ℝ) + 1) + 1 < hSlope M := by
    unfold hSlope
    have : ((j.val : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt j.isLt)
    linarith
  have hsw_b := abs_le.mp (le_of_eq (abs_sw c j))
  have hs1_lo : 20 * (v.val : ℝ) + 2 < s1 := by
    dsimp only [s1]; rw [lt_div_iff₀ hH_pos]; unfold z1Cross zp; dsimp only [v]; linarith
  have hs1_hi : s1 < 20 * (v.val : ℝ) + 3 := by
    dsimp only [s1]; rw [div_lt_iff₀ hH_pos]; unfold z1Cross zp; dsimp only [v]; linarith
  have hHs1 : hSlope M * s1 = z1Cross c j := mul_div_cancel₀ _ (ne_of_gt hH_pos)
  -- Step C1: at zv M v, shift X0: 0 -> -1/2 and W: +-1/4 -> +-5
  have hC1 := mkRectLoop_homotopic hM c
    (fun τ => -(1 / 2) * τ.1) (fun _ => 0)
    (fun _ => zv M v) (fun τ => (1 - τ.1) * (1 / 4) + τ.1 * 5)
    (fun _ => zv M v) (fun τ => -((1 - τ.1) * (1 / 4) + τ.1 * 5))
    (continuous_const.mul continuous_subtype_val) continuous_const continuous_const
    (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const))
    continuous_const
    ((((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)).neg)
    (fun τ _ => balloon_nonposX_disjoint hM c v (s := 20 * (v.val : ℝ) + 3)
      (by linarith) (by linarith) (by linarith) (fun m => Or.inr (zv_ne_zp c v m))
      (by rw [pt4_0]; linarith [τ.2.1]) rfl (Or.inl (by rw [pt4_3]; linarith [τ.2.1, τ.2.2])))
    (fun τ _ => balloon_nonposX_disjoint hM c v (s := 20 * (v.val : ℝ) + 3)
      (by linarith) (by linarith) (by linarith) (fun m => Or.inr (zv_ne_zp c v m))
      (by rw [pt4_0]; linarith [τ.2.1]) (by rw [pt4_2]; unfold zv; ring)
      (Or.inr (by rw [pt4_0, pt4_1]; nlinarith [τ.2.1, τ.2.2])))
    (fun τ _ => balloon_nonposX_disjoint hM c v (s := 20 * (v.val : ℝ) + 3)
      (by linarith) (by linarith) (by linarith) (fun m => Or.inr (zv_ne_zp c v m))
      (by rw [pt4_0]; linarith [τ.2.1]) rfl (Or.inl (by rw [pt4_3]; linarith [τ.2.1, τ.2.2])))
  -- Step C2: at X0 = -1/2, slide s from 20*v + 3 to s1
  let sC2 : unitInterval → ℝ := fun τ => (1 - τ.1) * (20 * (v.val : ℝ) + 3) + τ.1 * s1
  have csC2 : Continuous sC2 :=
    ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  have hC2 := mkRectLoop_homotopic hM c
    (fun _ => -(1 / 2)) (fun _ => 0)
    (fun τ => hSlope M * sC2 τ) (fun _ => 5)
    (fun τ => hSlope M * sC2 τ) (fun _ => -5)
    continuous_const continuous_const
    (continuous_const.mul csC2) continuous_const
    (continuous_const.mul csC2) continuous_const
    (fun τ _ => balloon_nonposX_disjoint hM c v (s := sC2 τ)
      (by dsimp only [sC2]; nlinarith [τ.2.1, τ.2.2, hs1_lo])
      (by dsimp only [sC2]; nlinarith [τ.2.1, τ.2.2, hs1_hi])
      (by dsimp only [sC2]; nlinarith [τ.2.1, τ.2.2, hs1_lo, hv_nn])
      (fun _ => Or.inl rfl) (by rw [pt4_0]; norm_num) rfl (Or.inl (by rw [pt4_3]; norm_num)))
    (fun τ _ => balloon_nonposX_disjoint hM c v (s := sC2 τ)
      (by dsimp only [sC2]; nlinarith [τ.2.1, τ.2.2, hs1_lo])
      (by dsimp only [sC2]; nlinarith [τ.2.1, τ.2.2, hs1_hi])
      (by dsimp only [sC2]; nlinarith [τ.2.1, τ.2.2, hs1_lo, hv_nn])
      (fun _ => Or.inl rfl) (by rw [pt4_0]; norm_num) (by rw [pt4_2]; ring)
      (Or.inr (by rw [pt4_0, pt4_1]; norm_num)))
    (fun τ _ => balloon_nonposX_disjoint hM c v (s := sC2 τ)
      (by dsimp only [sC2]; nlinarith [τ.2.1, τ.2.2, hs1_lo])
      (by dsimp only [sC2]; nlinarith [τ.2.1, τ.2.2, hs1_hi])
      (by dsimp only [sC2]; nlinarith [τ.2.1, τ.2.2, hs1_lo, hv_nn])
      (fun _ => Or.inl rfl) (by rw [pt4_0]; norm_num) rfl (Or.inl (by rw [pt4_3]; norm_num)))
  -- Step C3: at Z = z1Cross c j, shift X0: -1/2 -> 0 and lift Y_low: 0 -> 1/2
  have hC3 := mkRectLoop_homotopic hM c
    (fun τ => -(1 / 2) * (1 - τ.1)) (fun τ => (1 / 2) * τ.1)
    (fun _ => z1Cross c j) (fun _ => 5)
    (fun _ => z1Cross c j) (fun _ => -5)
    (continuous_const.mul (continuous_const.sub continuous_subtype_val))
    (continuous_const.mul continuous_subtype_val)
    continuous_const continuous_const continuous_const continuous_const
    (fun τ _ => balloon_nonposX_disjoint hM c v (s := s1)
      (by linarith) (by linarith) (by linarith)
      (fun m => Or.inr (by rw [hHs1]; exact z1Cross_ne_zp c j m))
      (by rw [pt4_0]; linarith [τ.2.2]) (by rw [pt4_2, hHs1])
      (Or.inl (by rw [pt4_3]; norm_num)))
    (fun τ _ => balloon_nonposX_disjoint hM c v (s := s1)
      (by linarith) (by linarith) (by linarith)
      (fun m => Or.inr (by rw [hHs1]; exact z1Cross_ne_zp c j m))
      (by rw [pt4_0]; linarith [τ.2.2]) (by rw [pt4_2, hHs1]; ring)
      (Or.inr (by rw [pt4_0, pt4_1]; nlinarith [τ.2.1, τ.2.2])))
    (fun τ _ => balloon_nonposX_disjoint hM c v (s := s1)
      (by linarith) (by linarith) (by linarith)
      (fun m => Or.inr (by rw [hHs1]; exact z1Cross_ne_zp c j m))
      (by rw [pt4_0]; linarith [τ.2.2]) (by rw [pt4_2, hHs1])
      (Or.inl (by rw [pt4_3]; norm_num)))
  unfold meridianLoop gammaPosLoop
  rw [mkRectLoop_homotopic_step hM c hC1
      (by change (0 : ℝ) = -(1 / 2) * 0; norm_num) rfl rfl
      (by change (1 / 4 : ℝ) = (1 - 0) * (1 / 4) + 0 * 5; norm_num) rfl
      (by change -(1 / 4 : ℝ) = -((1 - 0) * (1 / 4) + 0 * 5); norm_num)]
  rw [mkRectLoop_homotopic_step hM c hC2
      (by change -(1 / 2 : ℝ) * 1 = -(1 / 2); norm_num) rfl
      (by dsimp only [sC2]; unfold zv; change _ = hSlope M * ((1 - 0) * (20 * (v.val : ℝ) + 3) + 0 * s1); ring)
      (by change (1 - (1 : ℝ)) * (1 / 4) + 1 * 5 = 5; norm_num)
      (by dsimp only [sC2]; unfold zv; change _ = hSlope M * ((1 - 0) * (20 * (v.val : ℝ) + 3) + 0 * s1); ring)
      (by change -((1 - (1 : ℝ)) * (1 / 4) + 1 * 5) = -5; norm_num)]
  rw [mkRectLoop_homotopic_step hM c hC3
      (by change -(1 / 2 : ℝ) = -(1 / 2) * (1 - 0); norm_num)
      (by change (0 : ℝ) = (1 / 2) * 0; norm_num)
      (by dsimp only [sC2]; change hSlope M * ((1 - 1) * (20 * (v.val : ℝ) + 3) + 1 * s1) = _; rw [← hHs1]; ring)
      rfl
      (by dsimp only [sC2]; change hSlope M * ((1 - 1) * (20 * (v.val : ℝ) + 3) + 1 * s1) = _; rw [← hHs1]; ring)
      rfl]
  congr 1
  exact mkRectLoop_eq hM c
    (by change -(1 / 2 : ℝ) * (1 - 1) = 0; norm_num)
    (by change (1 / 2 : ℝ) * 1 = 1 / 2; norm_num)
    rfl rfl rfl rfl _ _ _ _ _ _

-- Stacked-cube conjugation: [LinLoop] = [gammaLoop] . [LoutLoop] . [gammaLoop]^-1
lemma stacked_cube_conjugation {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool)
    (j : Fin M) :
    Path.Homotopic.Quotient.mk (LinLoop hM c j) =
      (Path.Homotopic.Quotient.mk (gammaLoop hM c j)).trans
        ((Path.Homotopic.Quotient.mk (LoutLoop hM c j)).trans
          (Path.Homotopic.Quotient.mk (gammaLoop hM c j)).symm) := by
  let Z₁ := z1Cross c j
  let Z₂ := z2Cross c j
  let W_in := wInCross c j
  let W_out := wOutCross c j
  let zLoB := zp c j - 1
  let zHiB := zp c j + 1
  have hZ1_in : zLoB ≤ Z₁ ∧ Z₁ ≤ zHiB := by
    have hb := abs_le.mp (le_of_eq (z1Cross_sub_zp_abs c j))
    exact ⟨by dsimp only [zLoB, Z₁]; linarith, by dsimp only [zHiB, Z₁]; linarith⟩
  have hZ2_in : zLoB ≤ Z₂ ∧ Z₂ ≤ zHiB := by
    have hb := abs_le.mp (le_of_eq (z2Cross_sub_zp_abs c j))
    exact ⟨by dsimp only [zLoB, Z₂]; linarith, by dsimp only [zHiB, Z₂]; linarith⟩
  have hWin_in : -5 ≤ W_in ∧ W_in ≤ 5 := by
    have hb := abs_le.mp (le_of_eq (wInCross_abs c j))
    exact ⟨by linarith, by linarith⟩
  have hWout_in : -5 ≤ W_out ∧ W_out ≤ 5 := by
    have hb := abs_le.mp (le_of_eq (wOutCross_abs c j))
    exact ⟨by linarith, by linarith⟩
  -- Box disjointness helpers from slice_X0_not_mem_range
  have box_pillar : ∀ (Z W : ℝ), zLoB ≤ Z → Z ≤ zHiB → -5 ≤ W → W ≤ 5 →
      Z ≠ zp c j → W ≠ 0 →
      ∀ A : E4, inBox 0 0 0 2 Z Z W W A → A ∉ Set.range (ribbonEmbed c) := by
    intro Z W hz1 hz2 hw1 hw2 hZne hWne A ⟨ax1, ax2, ay1, _, az1, az2, aw1, aw2⟩
    exact slice_X0_not_mem_range hM c j (by linarith) ay1
      (abs_le.mpr ⟨by dsimp only [zLoB] at hz1; linarith, by dsimp only [zHiB] at hz2; linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩)
      (Or.inr (by intro h; apply hZne; linarith))
      (Or.inr (by intro h; apply hWne; linarith))
  have box_upperW : ∀ (W : ℝ), -5 ≤ W → W ≤ 5 → W ≠ 0 →
      ∀ A : E4, inBox 0 0 (1 / 2) 2 zLoB zHiB W W A → A ∉ Set.range (ribbonEmbed c) := by
    intro W hw1 hw2 hWne A ⟨ax1, ax2, ay1, _, az1, az2, aw1, aw2⟩
    exact slice_X0_not_mem_range hM c j (by linarith) (by linarith)
      (abs_le.mpr ⟨by dsimp only [zLoB] at az1; linarith, by dsimp only [zHiB] at az2; linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩)
      (Or.inl (by linarith))
      (Or.inr (by intro h; apply hWne; linarith))
  have box_sideZ : ∀ (Z : ℝ), zLoB ≤ Z → Z ≤ zHiB → Z ≠ zp c j →
      ∀ A : E4, inBox 0 0 0 (1 / 2) Z Z (-5) 5 A → A ∉ Set.range (ribbonEmbed c) := by
    intro Z hz1 hz2 hZne A ⟨ax1, ax2, ay1, ay2, az1, az2, aw1, aw2⟩
    exact slice_X0_not_mem_range hM c j (by linarith) ay1
      (abs_le.mpr ⟨by dsimp only [zLoB] at hz1; linarith, by dsimp only [zHiB] at hz2; linarith⟩)
      (abs_le.mpr ⟨aw1, aw2⟩)
      (Or.inr (by intro h; apply hZne; linarith))
      (Or.inl (by linarith))
  have box_flatY : ∀ (Y : ℝ), 0 ≤ Y → Y ≠ 1 / 10 → Y ≠ 1 →
      ∀ A : E4, inBox 0 0 Y Y zLoB zHiB (-5) 5 A → A ∉ Set.range (ribbonEmbed c) := by
    intro Y hY0 hY10 hY1 A ⟨ax1, ax2, ay1, ay2, az1, az2, aw1, aw2⟩
    exact slice_X0_not_mem_range hM c j (by linarith) (by linarith)
      (abs_le.mpr ⟨by dsimp only [zLoB] at az1; linarith, by dsimp only [zHiB] at az2; linarith⟩)
      (abs_le.mpr ⟨aw1, aw2⟩)
      (Or.inl (by intro h; apply hY10; linarith))
      (Or.inl (by intro h; apply hY1; linarith))
  -- 8 cube vertices
  let A₀_in : Comp c := ⟨pt4 0 0 Z₁ W_in, box_pillar Z₁ W_in hZ1_in.1 hZ1_in.2 hWin_in.1 hWin_in.2
    (z1Cross_ne_zp_self c j) (wInCross_ne_zero c j) _ (inBox_pt4 le_rfl le_rfl le_rfl (by norm_num) le_rfl le_rfl le_rfl le_rfl)⟩
  let B₀_in : Comp c := ⟨pt4 0 0 Z₂ W_in, box_pillar Z₂ W_in hZ2_in.1 hZ2_in.2 hWin_in.1 hWin_in.2
    (z2Cross_ne_zp_self c j) (wInCross_ne_zero c j) _ (inBox_pt4 le_rfl le_rfl le_rfl (by norm_num) le_rfl le_rfl le_rfl le_rfl)⟩
  let A₁_in : Comp c := ⟨pt4 0 (1 / 2) Z₁ W_in, box_pillar Z₁ W_in hZ1_in.1 hZ1_in.2 hWin_in.1 hWin_in.2
    (z1Cross_ne_zp_self c j) (wInCross_ne_zero c j) _ (inBox_pt4 le_rfl le_rfl (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl)⟩
  let B₁_in : Comp c := ⟨pt4 0 (1 / 2) Z₂ W_in, box_pillar Z₂ W_in hZ2_in.1 hZ2_in.2 hWin_in.1 hWin_in.2
    (z2Cross_ne_zp_self c j) (wInCross_ne_zero c j) _ (inBox_pt4 le_rfl le_rfl (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl)⟩
  let A₀_out : Comp c := ⟨pt4 0 0 Z₁ W_out, box_pillar Z₁ W_out hZ1_in.1 hZ1_in.2 hWout_in.1 hWout_in.2
    (z1Cross_ne_zp_self c j) (wOutCross_ne_zero c j) _ (inBox_pt4 le_rfl le_rfl le_rfl (by norm_num) le_rfl le_rfl le_rfl le_rfl)⟩
  let B₀_out : Comp c := ⟨pt4 0 0 Z₂ W_out, box_pillar Z₂ W_out hZ2_in.1 hZ2_in.2 hWout_in.1 hWout_in.2
    (z2Cross_ne_zp_self c j) (wOutCross_ne_zero c j) _ (inBox_pt4 le_rfl le_rfl le_rfl (by norm_num) le_rfl le_rfl le_rfl le_rfl)⟩
  let A₁_out : Comp c := ⟨pt4 0 (1 / 2) Z₁ W_out, box_pillar Z₁ W_out hZ1_in.1 hZ1_in.2 hWout_in.1 hWout_in.2
    (z1Cross_ne_zp_self c j) (wOutCross_ne_zero c j) _ (inBox_pt4 le_rfl le_rfl (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl)⟩
  let B₁_out : Comp c := ⟨pt4 0 (1 / 2) Z₂ W_out, box_pillar Z₂ W_out hZ2_in.1 hZ2_in.2 hWout_in.1 hWout_in.2
    (z2Cross_ne_zp_self c j) (wOutCross_ne_zero c j) _ (inBox_pt4 le_rfl le_rfl (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl)⟩
  -- 12 cube edges
  let vA_in : Path A₁_in A₀_in := segPath A₁_in A₀_in fun t =>
    box_pillar Z₁ W_in hZ1_in.1 hZ1_in.2 hWin_in.1 hWin_in.2 (z1Cross_ne_zp_self c j) (wInCross_ne_zero c j) _
      (inBox_segE4 (inBox_pt4 le_rfl le_rfl (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl)
        (inBox_pt4 le_rfl le_rfl le_rfl (by norm_num) le_rfl le_rfl le_rfl le_rfl) t)
  let vB_in : Path B₁_in B₀_in := segPath B₁_in B₀_in fun t =>
    box_pillar Z₂ W_in hZ2_in.1 hZ2_in.2 hWin_in.1 hWin_in.2 (z2Cross_ne_zp_self c j) (wInCross_ne_zero c j) _
      (inBox_segE4 (inBox_pt4 le_rfl le_rfl (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl)
        (inBox_pt4 le_rfl le_rfl le_rfl (by norm_num) le_rfl le_rfl le_rfl le_rfl) t)
  let vA_out : Path A₁_out A₀_out := segPath A₁_out A₀_out fun t =>
    box_pillar Z₁ W_out hZ1_in.1 hZ1_in.2 hWout_in.1 hWout_in.2 (z1Cross_ne_zp_self c j) (wOutCross_ne_zero c j) _
      (inBox_segE4 (inBox_pt4 le_rfl le_rfl (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl)
        (inBox_pt4 le_rfl le_rfl le_rfl (by norm_num) le_rfl le_rfl le_rfl le_rfl) t)
  let vB_out : Path B₁_out B₀_out := segPath B₁_out B₀_out fun t =>
    box_pillar Z₂ W_out hZ2_in.1 hZ2_in.2 hWout_in.1 hWout_in.2 (z2Cross_ne_zp_self c j) (wOutCross_ne_zero c j) _
      (inBox_segE4 (inBox_pt4 le_rfl le_rfl (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl)
        (inBox_pt4 le_rfl le_rfl le_rfl (by norm_num) le_rfl le_rfl le_rfl le_rfl) t)
  let z₀_in : Path A₀_in B₀_in := segPath A₀_in B₀_in fun t =>
    box_flatY 0 le_rfl (by norm_num) (by norm_num) _
      (inBox_segE4 (inBox_pt4 le_rfl le_rfl le_rfl le_rfl hZ1_in.1 hZ1_in.2 hWin_in.1 hWin_in.2)
        (inBox_pt4 le_rfl le_rfl le_rfl le_rfl hZ2_in.1 hZ2_in.2 hWin_in.1 hWin_in.2) t)
  let z₀_out : Path A₀_out B₀_out := segPath A₀_out B₀_out fun t =>
    box_flatY 0 le_rfl (by norm_num) (by norm_num) _
      (inBox_segE4 (inBox_pt4 le_rfl le_rfl le_rfl le_rfl hZ1_in.1 hZ1_in.2 hWout_in.1 hWout_in.2)
        (inBox_pt4 le_rfl le_rfl le_rfl le_rfl hZ2_in.1 hZ2_in.2 hWout_in.1 hWout_in.2) t)
  let z₁_in : Path A₁_in B₁_in := segPath A₁_in B₁_in fun t =>
    box_flatY (1 / 2) (by norm_num) (by norm_num) (by norm_num) _
      (inBox_segE4 (inBox_pt4 le_rfl le_rfl le_rfl le_rfl hZ1_in.1 hZ1_in.2 hWin_in.1 hWin_in.2)
        (inBox_pt4 le_rfl le_rfl le_rfl le_rfl hZ2_in.1 hZ2_in.2 hWin_in.1 hWin_in.2) t)
  let z₁_out : Path A₁_out B₁_out := segPath A₁_out B₁_out fun t =>
    box_flatY (1 / 2) (by norm_num) (by norm_num) (by norm_num) _
      (inBox_segE4 (inBox_pt4 le_rfl le_rfl le_rfl le_rfl hZ1_in.1 hZ1_in.2 hWout_in.1 hWout_in.2)
        (inBox_pt4 le_rfl le_rfl le_rfl le_rfl hZ2_in.1 hZ2_in.2 hWout_in.1 hWout_in.2) t)
  let w₀_A : Path A₀_in A₀_out := segPath A₀_in A₀_out fun t =>
    box_sideZ Z₁ hZ1_in.1 hZ1_in.2 (z1Cross_ne_zp_self c j) _
      (inBox_segE4 (inBox_pt4 le_rfl le_rfl le_rfl (by norm_num) le_rfl le_rfl hWin_in.1 hWin_in.2)
        (inBox_pt4 le_rfl le_rfl le_rfl (by norm_num) le_rfl le_rfl hWout_in.1 hWout_in.2) t)
  let w₀_B : Path B₀_in B₀_out := segPath B₀_in B₀_out fun t =>
    box_sideZ Z₂ hZ2_in.1 hZ2_in.2 (z2Cross_ne_zp_self c j) _
      (inBox_segE4 (inBox_pt4 le_rfl le_rfl le_rfl (by norm_num) le_rfl le_rfl hWin_in.1 hWin_in.2)
        (inBox_pt4 le_rfl le_rfl le_rfl (by norm_num) le_rfl le_rfl hWout_in.1 hWout_in.2) t)
  let w₁_A : Path A₁_in A₁_out := segPath A₁_in A₁_out fun t =>
    box_sideZ Z₁ hZ1_in.1 hZ1_in.2 (z1Cross_ne_zp_self c j) _
      (inBox_segE4 (inBox_pt4 le_rfl le_rfl (by norm_num) le_rfl le_rfl le_rfl hWin_in.1 hWin_in.2)
        (inBox_pt4 le_rfl le_rfl (by norm_num) le_rfl le_rfl le_rfl hWout_in.1 hWout_in.2) t)
  let w₁_B : Path B₁_in B₁_out := segPath B₁_in B₁_out fun t =>
    box_sideZ Z₂ hZ2_in.1 hZ2_in.2 (z2Cross_ne_zp_self c j) _
      (inBox_segE4 (inBox_pt4 le_rfl le_rfl (by norm_num) le_rfl le_rfl le_rfl hWin_in.1 hWin_in.2)
        (inBox_pt4 le_rfl le_rfl (by norm_num) le_rfl le_rfl le_rfl hWout_in.1 hWout_in.2) t)
  -- Upper arms uA_in, uB_in, uA_out, uB_out (down to Y = 1/2)
  have hDrop_half : ∀ (Z W : ℝ), zLoB ≤ Z → Z ≤ zHiB → -5 ≤ W → W ≤ 5 →
      Z ≠ zp c j → W ≠ 0 →
      ∀ t : unitInterval, pt4 0 ((1 - t.1) * 2 + t.1 * (1 / 2)) Z W ∉ Set.range (ribbonEmbed c) := by
    intro Z W hz1 hz2 hw1 hw2 hZne hWne t
    exact box_pillar Z W hz1 hz2 hw1 hw2 hZne hWne _
      (inBox_pt4 le_rfl le_rfl (by nlinarith [t.2.1, t.2.2]) (by nlinarith [t.2.1, t.2.2])
        le_rfl le_rfl le_rfl le_rfl)
  let uA_in := mkArm hM c 0 (1 / 2) Z₁ W_in A₁_in rfl
    (hDrop_half Z₁ W_in hZ1_in.1 hZ1_in.2 hWin_in.1 hWin_in.2 (z1Cross_ne_zp_self c j) (wInCross_ne_zero c j))
  let uB_in := mkArm hM c 0 (1 / 2) Z₂ W_in B₁_in rfl
    (hDrop_half Z₂ W_in hZ2_in.1 hZ2_in.2 hWin_in.1 hWin_in.2 (z2Cross_ne_zp_self c j) (wInCross_ne_zero c j))
  let uA_out := mkArm hM c 0 (1 / 2) Z₁ W_out A₁_out rfl
    (hDrop_half Z₁ W_out hZ1_in.1 hZ1_in.2 hWout_in.1 hWout_in.2 (z1Cross_ne_zp_self c j) (wOutCross_ne_zero c j))
  let uB_out := mkArm hM c 0 (1 / 2) Z₂ W_out B₁_out rfl
    (hDrop_half Z₂ W_out hZ2_in.1 hZ2_in.2 hWout_in.1 hWout_in.2 (z2Cross_ne_zp_self c j) (wOutCross_ne_zero c j))
  -- Pillar splitting lemma: [mkArm 0 0 Z W Q0] = [mkArm 0 (1/2) Z W Q1] . [segPath Q1 Q0]
  have arm_split : ∀ (Z W : ℝ) (hz1 : zLoB ≤ Z) (hz2 : Z ≤ zHiB) (hw1 : -5 ≤ W) (hw2 : W ≤ 5)
      (hZne : Z ≠ zp c j) (hWne : W ≠ 0)
      (Q0 Q1 : Comp c) (hQ0 : Q0.val = pt4 0 0 Z W) (hQ1 : Q1.val = pt4 0 (1 / 2) Z W)
      (hD0 : ∀ t : unitInterval, pt4 0 ((1 - t.1) * 2 + t.1 * 0) Z W ∉ Set.range (ribbonEmbed c))
      (hD1 : ∀ t : unitInterval, pt4 0 ((1 - t.1) * 2 + t.1 * (1 / 2)) Z W ∉ Set.range (ribbonEmbed c))
      (hv : ∀ t : unitInterval, segE4 Q1.val Q0.val t.1 ∉ Set.range (ribbonEmbed c)),
      Path.Homotopic.Quotient.mk (mkArm hM c 0 0 Z W Q0 hQ0 hD0) =
        (Path.Homotopic.Quotient.mk (mkArm hM c 0 (1 / 2) Z W Q1 hQ1 hD1)).trans
          (Path.Homotopic.Quotient.mk (segPath Q1 Q0 hv)) := by
    intro Z W hz1 hz2 hw1 hw2 hZne hWne Q0 Q1 hQ0 hQ1 hD0 hD1 hv
    unfold mkArm
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.trans_assoc]
    apply congrArg (fun β => (Path.Homotopic.Quotient.mk (topSeg hM c 0 Z W)).trans β)
    rw [← Path.Homotopic.Quotient.mk_trans]
    apply Path.Homotopic.Quotient.eq.mpr
    have hT : inBox 0 0 0 2 Z Z W W (topPt hM c 0 Z W).val :=
      ⟨le_rfl, le_rfl, by rw [topPt, pt4_1]; norm_num, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
    have h0b : inBox 0 0 0 2 Z Z W W Q0.val := by
      rw [hQ0]; exact ⟨le_rfl, le_rfl, le_rfl, by rw [pt4_1]; norm_num, le_rfl, le_rfl, le_rfl, le_rfl⟩
    have h1b : inBox 0 0 0 2 Z Z W W Q1.val := by
      rw [hQ1]; exact ⟨le_rfl, le_rfl, by rw [pt4_1]; norm_num, by rw [pt4_1]; norm_num, le_rfl, le_rfl, le_rfl, le_rfl⟩
    exact homotopic_of_box _ _ (box_pillar Z W hz1 hz2 hw1 hw2 hZne hWne)
      (inBox_segPath _ hT h0b)
      (inBox_trans _ _ (inBox_segPath _ hT h1b) (inBox_segPath _ h1b h0b))
  -- Upper W-wall lemma: [uA]^(-1) . [uB] = [z1_edge]
  have upper_wall : ∀ (W : ℝ) (hw1 : -5 ≤ W) (hw2 : W ≤ 5) (hWne : W ≠ 0)
      (Q1 Q2 : Comp c) (hQ1 : Q1.val = pt4 0 (1 / 2) Z₁ W) (hQ2 : Q2.val = pt4 0 (1 / 2) Z₂ W)
      (hD1 : ∀ t : unitInterval, pt4 0 ((1 - t.1) * 2 + t.1 * (1 / 2)) Z₁ W ∉ Set.range (ribbonEmbed c))
      (hD2 : ∀ t : unitInterval, pt4 0 ((1 - t.1) * 2 + t.1 * (1 / 2)) Z₂ W ∉ Set.range (ribbonEmbed c))
      (hz : ∀ t : unitInterval, segE4 Q1.val Q2.val t.1 ∉ Set.range (ribbonEmbed c)),
      (Path.Homotopic.Quotient.mk (mkArm hM c 0 (1 / 2) Z₁ W Q1 hQ1 hD1)).symm.trans
          (Path.Homotopic.Quotient.mk (mkArm hM c 0 (1 / 2) Z₂ W Q2 hQ2 hD2)) =
        Path.Homotopic.Quotient.mk (segPath Q1 Q2 hz) := by
    intro W hw1 hw2 hWne Q1 Q2 hQ1 hQ2 hD1 hD2 hz
    unfold mkArm
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
        quot_symm_trans, Path.Homotopic.Quotient.trans_assoc,
        ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (topSeg hM c 0 Z₁ W)).symm]
    let topEdge : Path (topPt hM c 0 Z₁ W) (topPt hM c 0 Z₂ W) :=
      segPath (topPt hM c 0 Z₁ W) (topPt hM c 0 Z₂ W) fun t =>
        high_Y_not_mem_range hM c (by
          change 1 < segE4 (pt4 0 2 Z₁ W) (pt4 0 2 Z₂ W) t.1 1
          rw [segE4_apply, pt4_1, pt4_1]; linarith)
    have htop_eq : (Path.Homotopic.Quotient.mk (topSeg hM c 0 Z₁ W)).symm.trans
        (Path.Homotopic.Quotient.mk (topSeg hM c 0 Z₂ W)) =
        Path.Homotopic.Quotient.mk topEdge := by
      rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans]
      apply Path.Homotopic.Quotient.eq.mpr
      exact homotopic_of_line _ _ fun τ s =>
        high_Y_not_mem_range hM c (by
          have hy1 : (((topSeg hM c 0 Z₁ W).symm.trans (topSeg hM c 0 Z₂ W)) s).val 1 = 2 := by
            rw [Path.trans_apply]; split_ifs
            · rw [Path.symm_apply]; unfold topSeg segPath; change segE4 x0Pt (pt4 0 2 Z₁ W) _ 1 = 2
              rw [segE4_apply, x0Pt, pt4_1, pt4_1]; ring
            · unfold topSeg segPath; change segE4 x0Pt (pt4 0 2 Z₂ W) _ 1 = 2
              rw [segE4_apply, x0Pt, pt4_1, pt4_1]; ring
          have hy2 : (topEdge s).val 1 = 2 := by
            unfold topEdge segPath; change segE4 (pt4 0 2 Z₁ W) (pt4 0 2 Z₂ W) _ 1 = 2
            rw [segE4_apply, pt4_1, pt4_1]; ring
          rw [segE4_apply, hy1, hy2]; linarith)
    rw [htop_eq, ← Path.Homotopic.Quotient.mk_symm,
        ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
    apply Path.Homotopic.Quotient.eq.mpr
    have hT1 : inBox 0 0 (1 / 2) 2 zLoB zHiB W W (topPt hM c 0 Z₁ W).val :=
      ⟨le_rfl, le_rfl, by rw [topPt, pt4_1]; norm_num, le_rfl, hZ1_in.1, hZ1_in.2, le_rfl, le_rfl⟩
    have hT2 : inBox 0 0 (1 / 2) 2 zLoB zHiB W W (topPt hM c 0 Z₂ W).val :=
      ⟨le_rfl, le_rfl, by rw [topPt, pt4_1]; norm_num, le_rfl, hZ2_in.1, hZ2_in.2, le_rfl, le_rfl⟩
    have h1b : inBox 0 0 (1 / 2) 2 zLoB zHiB W W Q1.val := by
      rw [hQ1]; exact ⟨le_rfl, le_rfl, le_rfl, by rw [pt4_1]; norm_num, hZ1_in.1, hZ1_in.2, le_rfl, le_rfl⟩
    have h2b : inBox 0 0 (1 / 2) 2 zLoB zHiB W W Q2.val := by
      rw [hQ2]; exact ⟨le_rfl, le_rfl, le_rfl, by rw [pt4_1]; norm_num, hZ2_in.1, hZ2_in.2, le_rfl, le_rfl⟩
    exact homotopic_of_box _ _ (box_upperW W hw1 hw2 hWne)
      (inBox_trans _ _ (inBox_symm _ (inBox_segPath _ hT1 h1b))
        (inBox_trans _ _ (inBox_segPath _ hT1 hT2) (inBox_segPath _ hT2 h2b)))
      (inBox_segPath _ h1b h2b)
  -- 4 cube face identities in Path.Homotopic.Quotient
  have face_Z1 : (Path.Homotopic.Quotient.mk w₁_A).trans (Path.Homotopic.Quotient.mk vA_out) =
      (Path.Homotopic.Quotient.mk vA_in).trans (Path.Homotopic.Quotient.mk w₀_A) := by
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
    apply Path.Homotopic.Quotient.eq.mpr
    have bA1i : inBox 0 0 0 (1 / 2) Z₁ Z₁ (-5) 5 A₁_in.val :=
      inBox_pt4 le_rfl le_rfl (by norm_num) le_rfl le_rfl le_rfl hWin_in.1 hWin_in.2
    have bA1o : inBox 0 0 0 (1 / 2) Z₁ Z₁ (-5) 5 A₁_out.val :=
      inBox_pt4 le_rfl le_rfl (by norm_num) le_rfl le_rfl le_rfl hWout_in.1 hWout_in.2
    have bA0i : inBox 0 0 0 (1 / 2) Z₁ Z₁ (-5) 5 A₀_in.val :=
      inBox_pt4 le_rfl le_rfl le_rfl (by norm_num) le_rfl le_rfl hWin_in.1 hWin_in.2
    have bA0o : inBox 0 0 0 (1 / 2) Z₁ Z₁ (-5) 5 A₀_out.val :=
      inBox_pt4 le_rfl le_rfl le_rfl (by norm_num) le_rfl le_rfl hWout_in.1 hWout_in.2
    exact homotopic_of_box _ _ (box_sideZ Z₁ hZ1_in.1 hZ1_in.2 (z1Cross_ne_zp_self c j))
      (inBox_trans _ _ (inBox_segPath _ bA1i bA1o) (inBox_segPath _ bA1o bA0o))
      (inBox_trans _ _ (inBox_segPath _ bA1i bA0i) (inBox_segPath _ bA0i bA0o))
  have face_Z2 : (Path.Homotopic.Quotient.mk w₁_B).trans (Path.Homotopic.Quotient.mk vB_out) =
      (Path.Homotopic.Quotient.mk vB_in).trans (Path.Homotopic.Quotient.mk w₀_B) := by
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
    apply Path.Homotopic.Quotient.eq.mpr
    have bB1i : inBox 0 0 0 (1 / 2) Z₂ Z₂ (-5) 5 B₁_in.val :=
      inBox_pt4 le_rfl le_rfl (by norm_num) le_rfl le_rfl le_rfl hWin_in.1 hWin_in.2
    have bB1o : inBox 0 0 0 (1 / 2) Z₂ Z₂ (-5) 5 B₁_out.val :=
      inBox_pt4 le_rfl le_rfl (by norm_num) le_rfl le_rfl le_rfl hWout_in.1 hWout_in.2
    have bB0i : inBox 0 0 0 (1 / 2) Z₂ Z₂ (-5) 5 B₀_in.val :=
      inBox_pt4 le_rfl le_rfl le_rfl (by norm_num) le_rfl le_rfl hWin_in.1 hWin_in.2
    have bB0o : inBox 0 0 0 (1 / 2) Z₂ Z₂ (-5) 5 B₀_out.val :=
      inBox_pt4 le_rfl le_rfl le_rfl (by norm_num) le_rfl le_rfl hWout_in.1 hWout_in.2
    exact homotopic_of_box _ _ (box_sideZ Z₂ hZ2_in.1 hZ2_in.2 (z2Cross_ne_zp_self c j))
      (inBox_trans _ _ (inBox_segPath _ bB1i bB1o) (inBox_segPath _ bB1o bB0o))
      (inBox_trans _ _ (inBox_segPath _ bB1i bB0i) (inBox_segPath _ bB0i bB0o))
  have face_Yhalf : (Path.Homotopic.Quotient.mk w₁_A).trans (Path.Homotopic.Quotient.mk z₁_out) =
      (Path.Homotopic.Quotient.mk z₁_in).trans (Path.Homotopic.Quotient.mk w₁_B) := by
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
    apply Path.Homotopic.Quotient.eq.mpr
    have bA1i : inBox 0 0 (1 / 2) (1 / 2) zLoB zHiB (-5) 5 A₁_in.val :=
      ⟨le_rfl, le_rfl, le_rfl, le_rfl, hZ1_in.1, hZ1_in.2, hWin_in.1, hWin_in.2⟩
    have bA1o : inBox 0 0 (1 / 2) (1 / 2) zLoB zHiB (-5) 5 A₁_out.val :=
      ⟨le_rfl, le_rfl, le_rfl, le_rfl, hZ1_in.1, hZ1_in.2, hWout_in.1, hWout_in.2⟩
    have bB1i : inBox 0 0 (1 / 2) (1 / 2) zLoB zHiB (-5) 5 B₁_in.val :=
      ⟨le_rfl, le_rfl, le_rfl, le_rfl, hZ2_in.1, hZ2_in.2, hWin_in.1, hWin_in.2⟩
    have bB1o : inBox 0 0 (1 / 2) (1 / 2) zLoB zHiB (-5) 5 B₁_out.val :=
      ⟨le_rfl, le_rfl, le_rfl, le_rfl, hZ2_in.1, hZ2_in.2, hWout_in.1, hWout_in.2⟩
    exact homotopic_of_box _ _ (box_flatY (1 / 2) (by norm_num) (by norm_num) (by norm_num))
      (inBox_trans _ _ (inBox_segPath _ bA1i bA1o) (inBox_segPath _ bA1o bB1o))
      (inBox_trans _ _ (inBox_segPath _ bA1i bB1i) (inBox_segPath _ bB1i bB1o))
  have face_Y0 : ((Path.Homotopic.Quotient.mk w₀_A).trans (Path.Homotopic.Quotient.mk z₀_out)).trans
      (Path.Homotopic.Quotient.mk w₀_B).symm = Path.Homotopic.Quotient.mk z₀_in := by
    rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
        ← Path.Homotopic.Quotient.mk_trans]
    apply Path.Homotopic.Quotient.eq.mpr
    have bA0i : inBox 0 0 0 0 zLoB zHiB (-5) 5 A₀_in.val :=
      ⟨le_rfl, le_rfl, le_rfl, le_rfl, hZ1_in.1, hZ1_in.2, hWin_in.1, hWin_in.2⟩
    have bA0o : inBox 0 0 0 0 zLoB zHiB (-5) 5 A₀_out.val :=
      ⟨le_rfl, le_rfl, le_rfl, le_rfl, hZ1_in.1, hZ1_in.2, hWout_in.1, hWout_in.2⟩
    have bB0i : inBox 0 0 0 0 zLoB zHiB (-5) 5 B₀_in.val :=
      ⟨le_rfl, le_rfl, le_rfl, le_rfl, hZ2_in.1, hZ2_in.2, hWin_in.1, hWin_in.2⟩
    have bB0o : inBox 0 0 0 0 zLoB zHiB (-5) 5 B₀_out.val :=
      ⟨le_rfl, le_rfl, le_rfl, le_rfl, hZ2_in.1, hZ2_in.2, hWout_in.1, hWout_in.2⟩
    exact homotopic_of_box _ _ (box_flatY 0 le_rfl (by norm_num) (by norm_num))
      (inBox_trans _ _ (inBox_trans _ _ (inBox_segPath _ bA0i bA0o) (inBox_segPath _ bA0o bB0o))
        (inBox_symm _ (inBox_segPath _ bB0i bB0o)))
      (inBox_segPath _ bA0i bB0i)
  -- Expand LinLoop, LoutLoop, gammaLoop into quotient classes
  let q_uAi := Path.Homotopic.Quotient.mk uA_in
  let q_uBi := Path.Homotopic.Quotient.mk uB_in
  let q_uAo := Path.Homotopic.Quotient.mk uA_out
  let q_uBo := Path.Homotopic.Quotient.mk uB_out
  let q_vAi := Path.Homotopic.Quotient.mk vA_in
  let q_vBi := Path.Homotopic.Quotient.mk vB_in
  let q_vAo := Path.Homotopic.Quotient.mk vA_out
  let q_vBo := Path.Homotopic.Quotient.mk vB_out
  let q_z0i := Path.Homotopic.Quotient.mk z₀_in
  let q_z0o := Path.Homotopic.Quotient.mk z₀_out
  let q_z1i := Path.Homotopic.Quotient.mk z₁_in
  let q_z1o := Path.Homotopic.Quotient.mk z₁_out
  let q_w0A := Path.Homotopic.Quotient.mk w₀_A
  let q_w0B := Path.Homotopic.Quotient.mk w₀_B
  let q_w1A := Path.Homotopic.Quotient.mk w₁_A
  let q_w1B := Path.Homotopic.Quotient.mk w₁_B
  have hLin_exp : Path.Homotopic.Quotient.mk (LinLoop hM c j) =
      (q_uAi.trans q_vAi).trans (q_z0i.trans (q_vBi.symm.trans q_uBi.symm)) := by
    unfold LinLoop mkRectLoop; dsimp only
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_symm, ← quot_symm_trans]
    refine congrArg₂ Path.Homotopic.Quotient.trans ?_
      (congrArg₂ Path.Homotopic.Quotient.trans rfl (congrArg Path.Homotopic.Quotient.symm ?_))
    · exact arm_split Z₁ W_in hZ1_in.1 hZ1_in.2 hWin_in.1 hWin_in.2
        (z1Cross_ne_zp_self c j) (wInCross_ne_zero c j) A₀_in A₁_in rfl rfl _ _ _
    · exact arm_split Z₂ W_in hZ2_in.1 hZ2_in.2 hWin_in.1 hWin_in.2
        (z2Cross_ne_zp_self c j) (wInCross_ne_zero c j) B₀_in B₁_in rfl rfl _ _ _
  have hLout_exp : Path.Homotopic.Quotient.mk (LoutLoop hM c j) =
      (q_uAo.trans q_vAo).trans (q_z0o.trans (q_vBo.symm.trans q_uBo.symm)) := by
    unfold LoutLoop mkRectLoop; dsimp only
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_symm, ← quot_symm_trans]
    refine congrArg₂ Path.Homotopic.Quotient.trans ?_
      (congrArg₂ Path.Homotopic.Quotient.trans rfl (congrArg Path.Homotopic.Quotient.symm ?_))
    · exact arm_split Z₁ W_out hZ1_in.1 hZ1_in.2 hWout_in.1 hWout_in.2
        (z1Cross_ne_zp_self c j) (wOutCross_ne_zero c j) A₀_out A₁_out rfl rfl _ _ _
    · exact arm_split Z₂ W_out hZ2_in.1 hZ2_in.2 hWout_in.1 hWout_in.2
        (z2Cross_ne_zp_self c j) (wOutCross_ne_zero c j) B₀_out B₁_out rfl rfl _ _ _
  have hgamma_exp : Path.Homotopic.Quotient.mk (gammaLoop hM c j) =
      q_uAi.trans (q_w1A.trans q_uAo.symm) := by
    unfold gammaLoop mkRectLoop; dsimp only
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  have hwall_out : q_uBo.symm.trans q_uAo = q_z1o.symm := by
    have h : q_uAo.symm.trans q_uBo = q_z1o :=
      upper_wall W_out hWout_in.1 hWout_in.2 (wOutCross_ne_zero c j) A₁_out B₁_out rfl rfl _ _ _
    have hsymm := congrArg Path.Homotopic.Quotient.symm h
    rw [quot_symm_trans, quot_symm_symm] at hsymm
    exact hsymm
  have hwall_in : q_z1i.symm.trans q_uAi.symm = q_uBi.symm := by
    have h : q_uAi.symm.trans q_uBi = q_z1i :=
      upper_wall W_in hWin_in.1 hWin_in.2 (wInCross_ne_zero c j) A₁_in B₁_in rfl rfl _ _ _
    have h1 : q_uAi.trans q_z1i = q_uBi := by
      rw [← h, ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
          Path.Homotopic.Quotient.refl_trans]
    rw [← h1, quot_symm_trans]
  have hface_Yhalf_inv : q_z1o.symm.trans q_w1A.symm = q_w1B.symm.trans q_z1i.symm := by
    have h := congrArg Path.Homotopic.Quotient.symm face_Yhalf
    rwa [quot_symm_trans, quot_symm_trans] at h
  have hface_Z2_inv : q_vBo.symm.trans q_w1B.symm = q_w0B.symm.trans q_vBi.symm := by
    have h := congrArg Path.Homotopic.Quotient.symm face_Z2
    rwa [quot_symm_trans, quot_symm_trans] at h
  -- Final algebraic assembly in Path.Homotopic.Quotient!
  rw [hLin_exp, hLout_exp, hgamma_exp,
      quot_symm_trans, quot_symm_trans, quot_symm_symm]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  -- Cancel q_uAo.symm . q_uAo
  rw [← Path.Homotopic.Quotient.trans_assoc q_uAo.symm q_uAo _,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  -- Replace q_uBo.symm . q_uAo -> q_z1o.symm
  rw [← Path.Homotopic.Quotient.trans_assoc q_uBo.symm q_uAo _, hwall_out]
  -- Replace q_z1o.symm . q_w1A.symm -> q_w1B.symm . q_z1i.symm
  rw [← Path.Homotopic.Quotient.trans_assoc q_z1o.symm q_w1A.symm _, hface_Yhalf_inv]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  -- Replace q_vBo.symm . q_w1B.symm -> q_w0B.symm . q_vBi.symm
  rw [← Path.Homotopic.Quotient.trans_assoc q_vBo.symm q_w1B.symm _, hface_Z2_inv]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  -- Replace q_w1A . q_vAo -> q_vAi . q_w0A
  rw [← Path.Homotopic.Quotient.trans_assoc q_w1A q_vAo _, face_Z1]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  -- Replace q_w0A . q_z0o . q_w0B.symm -> q_z0i
  have hY0_assoc : q_w0A.trans (q_z0o.trans (q_w0B.symm.trans (q_vBi.symm.trans (q_z1i.symm.trans q_uAi.symm)))) =
      q_z0i.trans (q_vBi.symm.trans (q_z1i.symm.trans q_uAi.symm)) := by
    rw [← Path.Homotopic.Quotient.trans_assoc q_z0o q_w0B.symm _,
        ← Path.Homotopic.Quotient.trans_assoc q_w0A (q_z0o.trans q_w0B.symm) _,
        ← Path.Homotopic.Quotient.trans_assoc q_w0A q_z0o q_w0B.symm, face_Y0]
  rw [hY0_assoc, hwall_in]

-- Wirtinger relation in FundamentalGroup (Comp c) (x0 hM c) and LeftInverse retraction!
theorem exists_section_retraction {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool) :
    ∃ (f : PresentedGroup (LinRels c) →* FundamentalGroup (Comp c) (x0 hM c))
      (ρ : FundamentalGroup (Comp c) (x0 hM c) →* PresentedGroup (LinRels c)),
      Function.LeftInverse ρ f := by
  obtain ⟨ρ, hρ⟩ := exists_retraction_rho hM c
  let g : Fin (M + 1) → FundamentalGroup (Comp c) (x0 hM c) := fun v =>
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (meridianLoop hM c v))
  have hrel : ∀ j : Fin M,
      let uj := if (c j).2 then g (c j).1 else (g (c j).1)⁻¹
      g j.castSucc * uj = uj * g j.succ := by
    intro j; dsimp only
    let γq := Path.Homotopic.Quotient.mk (gammaLoop hM c j)
    let γ_fg : FundamentalGroup (Comp c) (x0 hM c) := FundamentalGroup.fromPath γq
    have hconj : g j.castSucc = γ_fg⁻¹ * g j.succ * γ_fg := by
      dsimp only [g, γ_fg, γq]
      rw [meridian_castSucc_homotopic_Lin hM c j, meridian_succ_homotopic_Lout hM c j,
          stacked_cube_conjugation hM c j]
      rfl
    have hγ_rel : γ_fg = if (c j).2 then (g (c j).1)⁻¹ else g (c j).1 := by
      cases hfl : (c j).2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hsw_val : sw c j = -1 := by unfold sw; rw [hfl]; simp
        have hge : gammaLoop hM c j = gammaPosLoop hM c j :=
          mkRectLoop_eq hM c rfl rfl rfl
            (by unfold wInCross; rw [hsw_val]; norm_num)
            rfl
            (by unfold wOutCross; rw [hsw_val]; norm_num) _ _ _ _ _ _
        dsimp only [γ_fg, γq, g]
        rw [hge, meridian_color_homotopic_gammaPos hM c j]
      · simp only [↓reduceIte]
        have hsw_val : sw c j = 1 := by unfold sw; rw [hfl]; simp
        have hge : Path.Homotopic.Quotient.mk (gammaLoop hM c j) =
            (Path.Homotopic.Quotient.mk (gammaPosLoop hM c j)).symm := by
          symm
          unfold gammaPosLoop
          rw [mkRectLoop_symm_quot hM c 0 (1 / 2) (z1Cross c j) 5 (z1Cross c j) (-5) _ _ _
            (fun t => slice_X0_not_mem_range hM c j rfl (by rw [pt4_1]; norm_num)
              (by rw [pt4_2]; rw [show (1 - t.1) * z1Cross c j + t.1 * z1Cross c j = z1Cross c j by ring, z1Cross_sub_zp_abs])
              (by rw [pt4_3]; exact abs_le.mpr ⟨by linarith [t.2.1, t.2.2], by linarith [t.2.1, t.2.2]⟩)
              (Or.inl (by rw [pt4_1]; norm_num))
              (Or.inl (by rw [pt4_1]; norm_num)))]
          unfold gammaLoop
          congr 1
          exact mkRectLoop_eq hM c rfl rfl rfl
            (by unfold wInCross; rw [hsw_val]; norm_num)
            rfl
            (by unfold wOutCross; rw [hsw_val]; norm_num) _ _ _ _ _ _
        dsimp only [γ_fg, γq, g]
        rw [hge, meridian_color_homotopic_gammaPos hM c j]; rfl
    rw [hconj, hγ_rel]
    cases (c j).2
    · simp only [Bool.false_eq_true, ↓reduceIte]; group
    · simp only [↓reduceIte]; group
  have hf_rel : ∀ r ∈ LinRels c, FreeGroup.lift g r = 1 := by
    rintro _ ⟨j, rfl⟩
    have hsingle : ∀ p : Fin (M + 1) × Bool,
        FreeGroup.lift g (FreeGroup.mk [p]) = if p.2 then g p.1 else (g p.1)⁻¹ := by
      rintro ⟨x, b⟩; cases b <;> simp
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, hsingle]
    exact mul_inv_eq_one.mpr (hrel j)
  let f : PresentedGroup (LinRels c) →* FundamentalGroup (Comp c) (x0 hM c) :=
    PresentedGroup.toGroup hf_rel
  refine ⟨f, ρ, ?_⟩
  have hcomp : ρ.comp f = MonoidHom.id (PresentedGroup (LinRels c)) := by
    apply PresentedGroup.ext
    intro v
    change ρ (f (PresentedGroup.of (rels := LinRels c) v)) = genG c v
    rw [PresentedGroup.toGroup.of, hρ v]
  intro z
  exact DFunLike.congr_fun hcomp z

end
end ModACocycle


theorem OMA_sol_4 : R2Sub.H4 := by
  intro M c hM _
  obtain ⟨f, ρ, hleft⟩ := ModACocycle.exists_section_retraction hM c
  exact ⟨ModACocycle.x0 hM c, f, ρ, hleft⟩

theorem prove_target :
    OMA.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 :=
  R2Sub.main OMA_sol_1 OMA_sol_2 OMA_sol_3 OMA_sol_4

end OMA.P_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 :=
  OMA.P_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2.prove_target
