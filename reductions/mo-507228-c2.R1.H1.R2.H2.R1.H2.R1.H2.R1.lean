import OMAReductions.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1

-- Scott Patterson (@scottypotty62-sketch) with OpenAI Codex.
-- Adapted from SunReflect and smallreview/h13 at commit 5cb1ddc.

/-!
For the mixed starting moduli at length 13 we fix a common period 81259200.
Multiplication by seven is invertible modulo that period. Normalize
the residue to 7(a + 18j), where a indexes a channel and j indexes a
bit in its mask. Reversing all coefficients and changing the start
from R to −R−12 negates the represented residue. Thus the ten channels
0 through 9 suffice, even when a certificate uses some placements from
the opposite channel in reverse order.
-/
open Finset
namespace OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H2_R1

private theorem rev_cap {k : ℕ} (i : Fin k) : (i.rev.val.factorial * (k-1-i.rev.val).factorial) = (i.val.factorial * (k-1-i.val).factorial) := by
  have u : k-1-i.rev.val = i.val := by rw [Fin.val_rev]; omega
  have v : i.rev.val = k-1-i.val := by rw [Fin.val_rev]; omega
  rw [u,v,mul_comm]

theorem rev_guard {k P R Q : ℕ} {a : Fin k → ℕ} (g :
    ∀ p : ℕ, p.Prime → p < k → ∀ i : Fin k,
      Nat.gcd P (p ^ Nat.log p k) ∣ R + i.val →
      p ^ (i.val.factorial * (k-1-i.val).factorial).factorization p ∣ a i)
    (q : P ∣ R + Q + (k-1)) :
    ∀ p : ℕ, p.Prime → p < k → ∀ i : Fin k,
      Nat.gcd P (p ^ Nat.log p k) ∣ Q + i.val →
      p ^ (i.val.factorial * (k-1-i.val).factorial).factorization p ∣ a i.rev := by
  intro p hp pk i h
  rw [← rev_cap i]
  apply g p hp pk
  have s := Nat.dvd_sub ((Nat.gcd_dvd_left _ _).trans q) h
  rwa [show R+Q+(k-1) - (Q+i.val) = R+i.rev.val by rw [Fin.val_rev]; omega] at s

theorem rev_moment {k : ℕ} (a : Fin k → ℕ) :
    (∑ i, a i * i.val) + (∑ i : Fin k, a i.rev * i.val) = (∑ i, a i) * (k-1) := by
  have h := Equiv.sum_comp Fin.revPerm (fun i : Fin k => a i.rev * i.val)
  change ∑ i : Fin k, a i.rev.rev * i.rev.val = ∑ i : Fin k, a i.rev * i.val at h
  simp only [Fin.rev_rev] at h
  rw [← h, ← Finset.sum_add_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Nat.mul_add]
  congr 1
  rw [Fin.val_rev]
  omega

theorem reflect {k T z w : ℕ} (h :
    ∃ P R : ℕ, ∃ a : Fin k → ℕ, 0 < P ∧ R < P ∧
      (∀ i, 0 < a i ∧ a i ∣ (i.val.factorial * (k-1-i.val).factorial)) ∧
      (∀ p : ℕ, p.Prime → p < k → ∀ i : Fin k,
      Nat.gcd P (p ^ Nat.log p k) ∣ R + i.val →
      p ^ (i.val.factorial * (k-1-i.val).factorial).factorization p ∣ a i) ∧
      (∑ i, a i) ≤ (k-1).factorial ∧ (∑ i, a i) * P ∣ T ∧
      z ≡ (∑ i, a i) * R + (∑ i, a i * i.val) [MOD (∑ i, a i) * P]) (e : T ∣ z+w) :
    ∃ P R : ℕ, ∃ a : Fin k → ℕ, 0 < P ∧ R < P ∧
      (∀ i, 0 < a i ∧ a i ∣ (i.val.factorial * (k-1-i.val).factorial)) ∧
      (∀ p : ℕ, p.Prime → p < k → ∀ i : Fin k,
      Nat.gcd P (p ^ Nat.log p k) ∣ R + i.val →
      p ^ (i.val.factorial * (k-1-i.val).factorial).factorization p ∣ a i) ∧
      (∑ i, a i) ≤ (k-1).factorial ∧ (∑ i, a i) * P ∣ T ∧
      w ≡ (∑ i, a i) * R + (∑ i, a i * i.val) [MOD (∑ i, a i) * P] := by
  obtain ⟨P,R,a,hp,_,ha,g,small,per,hz⟩ := h
  let Q := (P - (R + (k-1)) % P) % P
  have q : P ∣ R+Q+(k-1) := by
    apply Nat.dvd_of_mod_eq_zero
    let u := R+(k-1)
    have s := Nat.mod_lt u hp
    rw [show R+Q+(k-1) = u + ((P-u%P)%P) by dsimp [Q,u]; omega]
    rw [Nat.add_mod_mod,Nat.add_mod,Nat.add_mod_mod,
      Nat.add_sub_of_le s.le,Nat.mod_self]
  have mass : (∑ i : Fin k, a i.rev) = ∑ i, a i := Equiv.sum_comp Fin.revPerm a
  refine ⟨P,Q,(fun i => a i.rev),hp,Nat.mod_lt _ hp,?_,rev_guard g q,?_,?_,?_⟩
  · intro i
    simpa only [rev_cap] using ha i.rev
  · rwa [mass]
  · rwa [mass]
  rw [mass]
  apply Nat.ModEq.add_left_cancel hz
  apply (Nat.modEq_zero_iff_dvd.mpr (per.trans e)).trans
  symm
  apply Nat.modEq_zero_iff_dvd.mpr
  have idn :
      (∑ i, a i) * R + (∑ i, a i * i.val) +
        ((∑ i, a i) * Q + (∑ i : Fin k, a i.rev * i.val)) =
        (∑ i, a i) * (R+Q+(k-1)) := by
    rw [Nat.mul_add, Nat.mul_add, ← rev_moment a]
    omega
  rw [idn]
  exact Nat.mul_dvd_mul_left _ q

def H1 : Prop :=
  ∀ b : ℕ, (b = 0 ∨ b = 4 ∨ b = 8) → ∀ j : ℕ, j < 4514400 →
    let k : ℕ := 13
    let T : ℕ := 81259200
    ∃ u : ℕ, (u = b + 18*j ∨ b + 18*j + u = T) ∧
    ∃ P R : ℕ, ∃ a : Fin k → ℕ, 0 < P ∧ R < P ∧
      (∀ i, 0 < a i ∧ a i ∣ (i.val.factorial * (k-1-i.val).factorial)) ∧
      (∀ p : ℕ, p.Prime → p < k → ∀ i : Fin k,
      Nat.gcd P (p ^ Nat.log p k) ∣ R + i.val →
      p ^ (i.val.factorial * (k-1-i.val).factorial).factorization p ∣ a i) ∧
      (∑ i, a i) ≤ (k-1).factorial ∧ (∑ i, a i) * P ∣ T ∧
      7*u ≡ (∑ i, a i) * R + (∑ i, a i * i.val) [MOD (∑ i, a i) * P]

def H2 : Prop :=
  ∀ b : ℕ, (b = 1 ∨ b = 5 ∨ b = 9) → ∀ j : ℕ, j < 4514400 →
    let k : ℕ := 13
    let T : ℕ := 81259200
    ∃ u : ℕ, (u = b + 18*j ∨ b + 18*j + u = T) ∧
    ∃ P R : ℕ, ∃ a : Fin k → ℕ, 0 < P ∧ R < P ∧
      (∀ i, 0 < a i ∧ a i ∣ (i.val.factorial * (k-1-i.val).factorial)) ∧
      (∀ p : ℕ, p.Prime → p < k → ∀ i : Fin k,
      Nat.gcd P (p ^ Nat.log p k) ∣ R + i.val →
      p ^ (i.val.factorial * (k-1-i.val).factorial).factorization p ∣ a i) ∧
      (∑ i, a i) ≤ (k-1).factorial ∧ (∑ i, a i) * P ∣ T ∧
      7*u ≡ (∑ i, a i) * R + (∑ i, a i * i.val) [MOD (∑ i, a i) * P]

def H3 : Prop :=
  ∀ b : ℕ, (b = 2 ∨ b = 6) → ∀ j : ℕ, j < 4514400 →
    let k : ℕ := 13
    let T : ℕ := 81259200
    ∃ u : ℕ, (u = b + 18*j ∨ b + 18*j + u = T) ∧
    ∃ P R : ℕ, ∃ a : Fin k → ℕ, 0 < P ∧ R < P ∧
      (∀ i, 0 < a i ∧ a i ∣ (i.val.factorial * (k-1-i.val).factorial)) ∧
      (∀ p : ℕ, p.Prime → p < k → ∀ i : Fin k,
      Nat.gcd P (p ^ Nat.log p k) ∣ R + i.val →
      p ^ (i.val.factorial * (k-1-i.val).factorial).factorization p ∣ a i) ∧
      (∑ i, a i) ≤ (k-1).factorial ∧ (∑ i, a i) * P ∣ T ∧
      7*u ≡ (∑ i, a i) * R + (∑ i, a i * i.val) [MOD (∑ i, a i) * P]

def H4 : Prop :=
  ∀ b : ℕ, (b = 3 ∨ b = 7) → ∀ j : ℕ, j < 4514400 →
    let k : ℕ := 13
    let T : ℕ := 81259200
    ∃ u : ℕ, (u = b + 18*j ∨ b + 18*j + u = T) ∧
    ∃ P R : ℕ, ∃ a : Fin k → ℕ, 0 < P ∧ R < P ∧
      (∀ i, 0 < a i ∧ a i ∣ (i.val.factorial * (k-1-i.val).factorial)) ∧
      (∀ p : ℕ, p.Prime → p < k → ∀ i : Fin k,
      Nat.gcd P (p ^ Nat.log p k) ∣ R + i.val →
      p ^ (i.val.factorial * (k-1-i.val).factorial).factorization p ∣ a i) ∧
      (∑ i, a i) ≤ (k-1).factorial ∧ (∑ i, a i) * P ∣ T ∧
      7*u ≡ (∑ i, a i) * R + (∑ i, a i * i.val) [MOD (∑ i, a i) * P]

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1.H2 := by
  intro h0 h1 h2 h3
  refine ⟨81259200,by decide,?_⟩
  intro z _
  let v := z*69650743%81259200
  have hi : v < 81259200 := Nat.mod_lt _ (by decide)
  have eq : z ≡ 7*v [MOD 81259200] := by unfold Nat.ModEq; dsimp [v]; omega
  let w := if v%18 ≤ 9 then v else 81259200-v
  have norm : w < 81259200 ∧ w%18 ≤ 9 ∧ (w = v ∨ v+w = 81259200) := by
    dsimp [w]
    split
    · exact ⟨hi, by assumption, Or.inl rfl⟩
    next h =>
      have t := Nat.mod_lt v (by decide : 0 < 18)
      have e : (81259200-v) ≡ (18-v%18) [MOD 18] := by
        apply (Nat.mod_modEq v 18).symm.add_left_cancel
        rw [Nat.add_sub_of_le hi.le, Nat.add_sub_of_le t.le]
        decide
      have b : 18-v%18 ≤ 9 := by omega
      have ev : (81259200-v)%18 = 18-v%18 := by
        exact (Nat.mod_modEq _ _).trans e |>.eq_of_lt_of_lt (Nat.mod_lt _ (by decide)) (by omega)
      exact ⟨Nat.sub_lt (by decide) (lt_of_lt_of_le (by omega : 0 < v%18) (Nat.mod_le v 18)),
        ev.le.trans b, Or.inr (Nat.add_sub_of_le hi.le)⟩
  obtain ⟨hw,ha,flip⟩ := norm
  have hj : w/18 < 4514400 := by omega
  have select (b j : ℕ) (hb : b ≤ 9) (hj : j < 4514400) :
    let k : ℕ := 13
    let T : ℕ := 81259200
    ∃ u : ℕ, (u = b + 18*j ∨ b + 18*j + u = T) ∧
    ∃ P R : ℕ, ∃ a : Fin k → ℕ, 0 < P ∧ R < P ∧
      (∀ i, 0 < a i ∧ a i ∣ (i.val.factorial * (k-1-i.val).factorial)) ∧
      (∀ p : ℕ, p.Prime → p < k → ∀ i : Fin k,
      Nat.gcd P (p ^ Nat.log p k) ∣ R + i.val →
      p ^ (i.val.factorial * (k-1-i.val).factorial).factorization p ∣ a i) ∧
      (∑ i, a i) ≤ (k-1).factorial ∧ (∑ i, a i) * P ∣ T ∧
      7*u ≡ (∑ i, a i) * R + (∑ i, a i * i.val) [MOD (∑ i, a i) * P] := by
    rcases (show (b = 0 ∨ b = 4 ∨ b = 8) ∨ (b = 1 ∨ b = 5 ∨ b = 9) ∨
        (b = 2 ∨ b = 6) ∨ (b = 3 ∨ b = 7) by omega) with h|h|h|h
    · exact h0 b h j hj
    · exact h1 b h j hj
    · exact h2 b h j hj
    · exact h3 b h j hj
  obtain ⟨u,hu,row⟩ := select _ _ ha hj
  rw [Nat.mod_add_div] at hu
  have sign : z ≡ 7*u [MOD 81259200] ∨ 81259200 ∣ 7*u+z := by
    have parity : u = v ∨ u+v = 81259200 := by
      clear eq hw ha hj hi
      omega
    rcases parity with e|e
    · exact Or.inl (e.symm ▸ eq)
    · right
      apply Nat.modEq_zero_iff_dvd.mp
      apply (eq.add_left (7*u)).trans
      rw [← Nat.mul_add,e]
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  rcases sign with same|opposite
  · obtain ⟨P,R,a,hp,hr,ha,hg,hm,hd,he⟩ := row
    exact ⟨P,R,a,hp,hr,ha,hg,hm,hd,(same.of_dvd hd).trans he⟩
  · exact reflect row opposite

end OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H2_R1
