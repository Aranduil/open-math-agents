import OMAReductions.R_perfect_rhythmic_tilings_least_thresholds_R1_H2_R2
import Mathlib

-- Credit: @jmillertasirio
/-!
The folding argument is suggested in @flash631's reduction. We fold directly
from width T + L*q to width T. Each cell keeps its index, and only offsets
in the final part of the cell need to be reduced modulo L.
-/

private lemma cell_le {t O b d : ℤ} (a c : ℤ) (ht : 0 < t)
    (hb : O ≤ b) (hb' : b < O + t) (hd : O ≤ d) (hd' : d < O + t) :
    (a*t+b ≤ c*t+d ↔ a < c ∨ a = c ∧ b ≤ d) := by
  rcases lt_trichotomy a c with h | h | h
  · have := mul_le_mul_of_nonneg_right (show a+1 ≤ c by omega) ht.le
    exact iff_of_true (by linarith) (.inl h)
  · subst c
    simp
  · have := mul_le_mul_of_nonneg_right (show c+1 ≤ a by omega) ht.le
    exact iff_of_false (by linarith) (by omega)

private lemma fold_cell {T u L O : ℤ} (hL : 0 < L) (hT : L < T)
    (hu : T ≤ u) (huL : L ∣ u - T) (x : ℤ) :
    ∃ y : ℤ, L ∣ x - y ∧ ∀ a b : ℤ, O ≤ b → b + L < O + T →
      (a*T+b ≤ y ↔ a*u+b ≤ x) ∧ (y ≤ a*T+b ↔ x ≤ a*u+b) := by
  let c := (x-O)/u
  let d := O + (x-O)%u
  have hu0 : 0 < u := by omega
  have hd : O ≤ d := le_add_of_nonneg_right (Int.emod_nonneg _ hu0.ne')
  have hd' : d < O + u := by unfold d; have := Int.emod_lt_of_pos (x-O) hu0; omega
  have hx : x = c*u+d := by
    unfold c d
    linarith [Int.ediv_mul_add_emod (x-O) u]
  obtain ⟨e, he, he', hde, hcomp⟩ :
      ∃ e : ℤ, O ≤ e ∧ e < O + T ∧ L ∣ d-e ∧
        ∀ b, b + L < O + T → (b ≤ e ↔ b ≤ d) ∧ (e ≤ b ↔ d ≤ b) := by
    by_cases h : d < O + T
    · exact ⟨d, hd, h, by simp, fun _ _ => ⟨Iff.rfl, Iff.rfl⟩⟩
    let z := O+T-L
    have h₁ := Int.emod_nonneg (d-z) hL.ne'
    have h₂ := Int.emod_lt_of_pos (d-z) hL
    refine ⟨z+(d-z)%L, by unfold z at *; omega, by unfold z at *; omega, ?_, ?_⟩
    · refine ⟨(d-z)/L, ?_⟩
      linarith [Int.ediv_mul_add_emod (d-z) L]
    · intro b hb
      unfold z at *
      omega
  refine ⟨c*T+e, ?_, ?_⟩
  · rw [hx, show c*u+d-(c*T+e) = c*(u-T)+(d-e) by ring]
    exact dvd_add (dvd_mul_of_dvd_right huL _) hde
  intro a b hb hb'
  rw [hx, cell_le a c (by omega) hb (by omega) he he',
    cell_le a c hu0 hb (by omega) hd hd', cell_le c a (by omega) he he' hb (by omega),
    cell_le c a hu0 hd hd' hb (by omega), (hcomp b hb').1, (hcomp b hb').2]
  exact ⟨Iff.rfl, Iff.rfl⟩

private lemma fold_index {T u L : ℕ} {O x y a b v : ℤ} (hL : 0 < L)
    (huL : (L : ℤ) ∣ (u : ℤ) - T) (hxy : (L : ℤ) ∣ x - y)
    (cmp : ∀ c d : ℤ, O ≤ d → d + L < O + T →
      (c*T+d ≤ y ↔ c*u+d ≤ x) ∧ (y ≤ c*T+d ↔ x ≤ c*u+d))
    (hb : O ≤ b) (hb' : b + L < O + T) (hv : v ∣ (L : ℤ))
    (k : Fin u) (hx : x = a*u+b+v*k.val) :
    ∃ j : Fin T, y = a*T+b+v*j.val := by
  have hd : v ∣ y - (a*T+b) := by
    rw [show y - (a*T+b) = a*((u : ℤ)-T) + v*k.val - (x-y) by rw [hx]; ring]
    exact dvd_sub (dvd_add (dvd_mul_of_dvd_right (hv.trans huL) _) (dvd_mul_right v _))
      (hv.trans hxy)
  obtain ⟨p, hp⟩ := hd
  have hk : (k.val : ℤ) < u := by exact_mod_cast k.isLt
  have hk0 : 0 ≤ (k.val : ℤ) := by positivity
  have h0 := cmp a b hb hb'
  have h1 := cmp (a+v) b hb hb'
  have hn : v ≠ 0 := ne_zero_of_dvd_ne_zero (by omega : (L : ℤ) ≠ 0) hv
  have hbounds : 0 ≤ p ∧ p < (T : ℤ) := by
    rcases hn.lt_or_gt with hvn | hvp
    · have hle := h0.2.mpr (by linarith [mul_nonpos_of_nonpos_of_nonneg hvn.le hk0])
      have hgt : ¬ y ≤ (a+v)*T+b := mt h1.2.mp
        (by linarith [mul_lt_mul_of_neg_left hk hvn])
      constructor
      · by_contra! h
        linarith [mul_pos_of_neg_of_neg hvn h]
      · by_contra! h
        linarith [mul_le_mul_of_nonpos_left h hvn.le]
    · have hle := h0.1.mpr (by linarith [mul_nonneg hvp.le hk0])
      have hlt : ¬ (a+v)*T+b ≤ y := mt h1.1.mp
        (by linarith [mul_lt_mul_of_pos_left hk hvp])
      constructor
      · by_contra! h
        linarith [mul_neg_of_pos_of_neg hvp h]
      · by_contra! h
        linarith [mul_le_mul_of_nonneg_left h hvp.le]
  refine ⟨⟨p.toNat, by omega⟩, ?_⟩
  change y = a*T+b+v*(p.toNat : ℤ)
  rw [Int.toNat_of_nonneg hbounds.1]
  linarith

private def rowFamily {s r t : ℕ} : Fin s ⊕ (Fin r × Fin t) → Fin s ⊕ Fin r
  | .inl i => .inl i
  | .inr (i, _) => .inr i

theorem OMA.solution : OMA.R_perfect_rhythmic_tilings_least_thresholds_R1_H2_R2.H1 := by
  intro s r T L m O hL hT hO hs F fixed moving bound inj q
  let u := T + L*q
  have hstep : (L : ℤ) ∣ (u : ℤ) - T := by
    refine ⟨q, ?_⟩
    unfold u
    push_cast
    ring
  have hu : (T : ℤ) ≤ u := by unfold u; omega
  have pull (x : ℤ) :
      ∃ y : ℤ, (y ≤ 0 ↔ x ≤ 0) ∧
        (y ≤ 4 * ((s : ℤ) + r*T) ↔ x ≤ 4 * ((s : ℤ) + r*u)) ∧
        ∀ i j, F u i j = x → ∃ i', rowFamily i' = rowFamily i ∧ F T i' j = y := by
    obtain ⟨y, hd, cmp⟩ := fold_cell (O := O) (by omega) (by omega) hu hstep x
    refine ⟨y, ?_, ?_, ?_⟩
    · simpa using (cmp 0 0 hO (by omega)).2
    · have h := (cmp (4*r) (4*s) (by omega) hs).2
      convert h using 2 <;> ring
    intro i j hij
    cases i with
    | inl i =>
      obtain ⟨a,b,hb,hb',hf⟩ := fixed i j
      have hx := (hf u).symm.trans hij
      exact ⟨.inl i, rfl, (hf T).trans (le_antisymm
        ((cmp a b hb hb').1.mpr hx.le) ((cmp a b hb hb').2.mpr hx.ge))⟩
    | inr ik =>
      obtain ⟨i,k⟩ := ik
      obtain ⟨a,b,v,hb,hb',hv,hf⟩ := moving i j
      obtain ⟨p,hp⟩ := fold_index hL hstep hd cmp hb hb' hv k (hij.symm.trans (hf u k))
      exact ⟨.inr (i,p), rfl, (hf T p).trans hp.symm⟩
  constructor
  · intro i j
    obtain ⟨y, hlo, hhi, back⟩ := pull (F u i j)
    obtain ⟨i', _, hy⟩ := back i j rfl
    have hb := bound i' j
    rw [hy] at hb
    exact ⟨by
      change 1 ≤ F u i j
      have := mt hlo.mpr (by omega : ¬ y ≤ 0)
      omega, hhi.mp hb.2⟩
  · intro i k j l heq
    obtain ⟨y, _, _, back⟩ := pull (F u k l)
    obtain ⟨i', hi, hi'⟩ := back i j heq
    obtain ⟨k', hk, hk'⟩ := back k l rfl
    obtain ⟨hik, rfl⟩ := inj i' k' j l (hi'.trans hk'.symm)
    have same := hi.symm.trans ((congrArg rowFamily hik).trans hk)
    refine ⟨?_, rfl⟩
    rcases i with i | ⟨i,p⟩ <;> rcases k with k | ⟨k,z⟩ <;> simp [rowFamily] at same
    · rw [same]
    · subst k
      obtain ⟨a,b,v,_,_,hv,hf⟩ := moving i j
      rw [hf u p, hf u z] at heq
      have hn := ne_zero_of_dvd_ne_zero (by omega : (L : ℤ) ≠ 0) hv
      have he : (p.val : ℤ) = z.val := mul_left_cancel₀ hn (add_left_cancel heq)
      have : p = z := Fin.ext (by exact_mod_cast he)
      rw [this]
