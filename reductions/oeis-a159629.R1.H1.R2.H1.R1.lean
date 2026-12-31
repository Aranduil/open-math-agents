import OMAReductions.R_oeis_a159629_R1_H1_R2
import Mathlib

/-!
# Descending square offsets by finite block matches
Credit: @Zihanbubu. Source: https://oeis.org/A159629.
Local criteria for @erubboli's approach-to-barrier step. The nonexpansion test
uses two target blocks, while a gain uses only one. The splicing lemma is proved.
The tests concern no fixed seed and no infinite embedding.
-/

namespace OMA.R_oeis_a159629_R1_H1_R2_H1_R1
open OMA.S_oeis_a159629

/-- Ordered colored paths may be joined even when the common bounds do not coincide. -/
def H1 : Prop :=
  ∀ (u v w p q r : ℕ), u ≤ v → v ≤ w →
    (∃ f : ℕ → ℕ, p ≤ f u ∧ f v ≤ q ∧
      ∀ j, u ≤ j → j < v → f j < f (j+1) ∧ c (f (j+1)) = c (j+1)) →
    (∃ g : ℕ → ℕ, q ≤ g v ∧ g w ≤ r ∧
      ∀ j, v ≤ j → j < w → g j < g (j+1) ∧ c (g (j+1)) = c (j+1)) →
    ∃ h : ℕ → ℕ, p ≤ h u ∧ h w ≤ r ∧
      ∀ j, u ≤ j → j < w → h j < h (j+1) ∧ c (h (j+1)) = c (j+1)

/-- A two-block match throughout a finite band of positive offsets. -/
def H2 : Prop :=
  ∀ k d : ℕ, 1 ≤ k → 1 ≤ d → d ≤ 2*k+4 →
    ∃ g : ℕ → ℕ, (2*k+d)^2 ≤ g (k^2) ∧ g ((k+1)^2) ≤ (2*k+d+2)^2 ∧
      ∀ j, k^2 ≤ j → j < (k+1)^2 → g j < g (j+1) ∧ c (g (j+1)) = c (j+1)

/-- Unboundedly many one-block matches at each fixed offset at least two. -/
def H3 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ K : ℕ, ∃ k ≥ K,
    ∃ g : ℕ → ℕ, (2*k+d)^2 ≤ g (k^2) ∧ g ((k+1)^2) ≤ (2*k+d+1)^2 ∧
      ∀ j, k^2 ≤ j → j < (k+1)^2 → g j < g (j+1) ∧ c (g (j+1)) = c (j+1)

theorem splice : H1 := by
  intro u v w p q r huv hvw hf hg
  obtain ⟨f,ha,hb,hf⟩ := hf
  obtain ⟨g,hb',hc,hg⟩ := hg
  refine ⟨fun j => if j ≤ v then f j else g j, by simpa [huv], ?_, ?_⟩
  · by_cases h : w ≤ v
    · have : w = v := by omega
      subst w
      simpa using hb.trans (hb'.trans hc)
    · simpa [h] using hc
  · intro j hu hj
    by_cases h : j < v
    · simpa [h.le, show j+1 ≤ v by omega] using hf j hu h
    obtain ⟨h₁,h₂⟩ := hg j (by omega) hj
    simp only [if_neg (show ¬ j+1 ≤ v by omega)]
    split_ifs with hjv
    · have : j = v := by omega
      subst j
      exact ⟨lt_of_le_of_lt (hb.trans hb') h₁,h₂⟩
    · exact ⟨h₁,h₂⟩

/-- One-block gains cannot be dispensed with, even without the two-block test. -/
theorem necessary (h : OMA.R_oeis_a159629_R1_H1_R2.H1) : H3 := by
  intro d hd K
  let s := K+d
  have hs : 0 < s := by unfold s; omega
  obtain ⟨N,hN⟩ := h (s^2) (by positivity)
  let M := N+s+1
  obtain ⟨_,f,hu,hv,hf⟩ := hN M (by unfold M; omega)
  by_contra hn
  have run : ∀ k ≥ s, k ≤ M → (2*k+d)^2 ≤ f (k^2) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      apply le_trans _ hu
      rw [show 16*s^2 = (4*s)^2 by ring]
      gcongr
      unfold s
      omega
    | succ k hk ih =>
      intro hM
      have kl : s^2 ≤ k^2 := by gcongr
      have km : (k+1)^2 ≤ M^2 := by gcongr
      have prev := ih (by omega)
      have big : (2*k+d+1)^2 < f ((k+1)^2) := by
        by_contra! hsmall
        exact hn ⟨k, by unfold s at hk; omega, f, prev, hsmall,
          fun j hj hj' => hf j (kl.trans hj) (hj'.trans_le km)⟩
      obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show (k+1)^2 ≠ 0 by positivity)
      have hjk : k^2 < (k+1)^2 := by nlinarith
      have col := (hf j (by omega) (by omega)).2
      rw [Nat.succ_eq_add_one] at hj
      rw [← hj, OMA.R_oeis_a159629_R1_H1_R2.square_color (by omega : 0 < k+1)] at col
      let z := f ((k+1)^2)
      have rep : ∃ v : Fin (c z) → ℕ, ∑ i, (v i)^2 = z :=
        @Nat.sInf_mem {r : ℕ | ∃ v : Fin r → ℕ, ∑ i, (v i)^2 = z}
          ⟨4, OMA.R_oeis_a159629_R1_H1_R2.represents_four z⟩
      change c z = 1 at col
      rw [col] at rep
      obtain ⟨v,hv'⟩ := rep
      simp only [Fin.sum_univ_one] at hv'
      change _ < z at big
      change _ ≤ z
      rw [← hv'] at big ⊢
      have gap : 2*k+d+1 < v 0 := by
        by_contra! h'
        exact (not_lt_of_ge (Nat.pow_le_pow_left h' 2)) big
      gcongr
      omega
  have last := (run M (by unfold M; omega) le_rfl).trans hv
  have gap : 2*M+1 < 2*M+d := by omega
  exact (not_le_of_gt (Nat.pow_lt_pow_left gap (by decide : 2 ≠ 0))) last

theorem main : H1 → H2 → H3 → OMA.R_oeis_a159629_R1_H1_R2.H1 := by
  intro join wide gain t ht
  let A (k d : ℕ) := t < k^2 ∧ ∃ f : ℕ → ℕ, 16*t ≤ f t ∧ f (k^2) ≤ (2*k+d)^2 ∧
    ∀ j, t ≤ j → j < k^2 → f j < f (j+1) ∧ c (f (j+1)) = c (j+1)
  have step (k d d' : ℕ) (prev : A k d)
      (g : ℕ → ℕ) (hg : (2*k+d)^2 ≤ g (k^2)) (he : g ((k+1)^2) ≤ (2*(k+1)+d')^2)
      (hp : ∀ j, k^2 ≤ j → j < (k+1)^2 → g j < g (j+1) ∧ c (g (j+1)) = c (j+1)) :
      A (k+1) d' := by
    have h : k^2 ≤ (k+1)^2 := by gcongr; omega
    exact ⟨prev.1.trans_le h, join _ _ _ _ _ _ prev.1.le h prev.2 ⟨g,hg,he,hp⟩⟩
  have persist (d K : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ K) (hb : d ≤ 2*K+4) (base : A K d) :
      ∀ k ≥ K, A k d := by
    intro k h
    induction k, h using Nat.le_induction with
    | base => exact base
    | succ k h ih =>
      obtain ⟨g,hu,hv,hp⟩ := wide k d (by omega) hd (by omega)
      refine step k d d ih g hu ?_ hp
      rwa [show 2*(k+1)+d = 2*k+d+2 by omega]
  let s := Nat.sqrt t
  have hs : 1 ≤ s := Nat.le_sqrt.mpr (by omega)
  have st : s^2 ≤ t := Nat.sqrt_le' t
  have ts : t < (s+1)^2 := Nat.lt_succ_sqrt' t
  have seed : A (s+1) (2*s+4) := by
    obtain ⟨g,hu,hv,hp⟩ := wide s (2*s+4) hs (by omega) le_rfl
    have hmono : ∀ m ≥ s^2, m ≤ t → g (s^2) ≤ g m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ m hm ih =>
        intro mt
        exact (ih (by omega)).trans (hp m hm (by omega)).1.le
    refine ⟨ts,g,?_,?_,fun j hj hj' => hp j (st.trans hj) hj'⟩
    · exact le_trans (by nlinarith : 16*t ≤ (2*s+(2*s+4))^2) (hu.trans (hmono t st le_rfl))
    · rwa [show 2*(s+1)+(2*s+4) = 2*s+(2*s+4)+2 by omega]
  have descend (d : ℕ) (hd : 1 ≤ d) : ∀ K : ℕ, 1 ≤ K → d ≤ 2*K+4 → A K d →
      ∃ L : ℕ, ∀ k ≥ L, A k 1 := by
    induction d, hd using Nat.le_induction with
    | base =>
      intro K hk hb aK
      exact ⟨K,persist 1 K le_rfl hk hb aK⟩
    | succ d hd ih =>
      intro K hk hb aK
      obtain ⟨k,hk',g,hu,hv,hp⟩ := gain (d+1) (by omega) K
      have cur := persist (d+1) K (by omega) hk hb aK k hk'
      refine ih (k+1) (by omega) (by omega) (step k (d+1) d cur g hu ?_ hp)
      rwa [show 2*(k+1)+d = 2*k+(d+1)+1 by omega]
  exact descend (2*s+4) (by omega) (s+1) (by omega) (by omega) seed

end OMA.R_oeis_a159629_R1_H1_R2_H1_R1
