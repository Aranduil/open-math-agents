import OMAReductions.R_oeis_a399797_R1
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Every periodic point of the multiplier-two map of period L lies below an
explicit bound depending only on L. Track the numerator and the product of
the smaller divisors around a cycle. This leaves an orbit boundedness problem
and a finite check for each length.
-/

namespace OMA.R_oeis_a399797_R1_H1_R2

open OMA.S_oeis_a399797

private theorem pair_attained (n : ℕ) (hn : 2 ≤ n) :
    ∃ u v, 1 ≤ u ∧ u ≤ v ∧ u*v = n ∧ u+v = minFactorSum n := by
  let P := fun s : ℕ => ∃ u v : ℕ, 1 ≤ u ∧ u ≤ v ∧ u*v = n ∧ u+v = s
  have fold (ds : List ℕ) (s : ℕ) (hs : P s) :
      P (ds.foldl (fun best d => if n % d = 0 then min best (d+n/d) else best) s) := by
    induction ds generalizing s with
    | nil => exact hs
    | cons d tail ih =>
      apply ih
      change P (if n % d = 0 then min s (d+n/d) else s)
      split
      next hd =>
        have hp : d * (n/d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)
        have hprod : 0 < d * (n/d) := hp.symm ▸ (by omega : 0 < n)
        have hpos : 0 < d ∧ 0 < n/d := by
          constructor <;> first | exact Nat.pos_of_mul_pos_left hprod | exact Nat.pos_of_mul_pos_right hprod
        rcases le_total s (d+n/d) with h | h
        · simpa [min_eq_left h] using hs
        · rw [min_eq_right h]
          rcases le_total d (n/d) with h | h
          · exact ⟨d,n/d,hpos.1,h,hp,rfl⟩
          · exact ⟨n/d,d,hpos.2,h,by simpa [Nat.mul_comm] using hp,Nat.add_comm ..⟩
      next => exact hs
  exact fold _ _ ⟨1,n,by decide,by omega,by simp,by omega⟩

private theorem one_step {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ step 2 n ∧ ∃ a b d : ℕ, 0 < b ∧ 0 < d ∧ a ≤ 2 ∧ b ≤ d^2 ∧
      d * step 2 n = a*n+b ∧ d * step 2 n ≤ 3*n := by
  unfold step
  split
  next => exact ⟨by omega,2,1,1,by decide,by decide,by decide,by decide,by ring,by omega⟩
  next =>
    obtain ⟨u,v,hu,huv,hp,hs⟩ := pair_attained n hn
    rw [← hs, ← hp]
    exact ⟨by omega,1,u^2,u,by positivity,hu,by decide,le_rfl,by ring,
      by nlinarith [Nat.mul_le_mul_left u huv]⟩

private theorem affine (t n : ℕ) (hn : 2 ≤ n) :
    ∃ A B D : ℕ, 0 < D ∧ (0 < t → 0 < B) ∧ A ≤ 2^t ∧
      B ≤ t * 2^t * D^2 ∧
      D * (step 2)^[t] n = A*n+B ∧ D * (step 2)^[t] n ≤ 3^t*n := by
  induction t generalizing n with
  | zero => exact ⟨1,0,1,by decide,by simp,by simp,by simp,by simp,by simp⟩
  | succ t ih =>
    obtain ⟨hn',a,b,d,hb,hd,ha,hbd,he,hs⟩ := one_step hn
    obtain ⟨A,B,D,hD,hB,hA,hbound,heq,hsize⟩ := ih _ hn'
    rw [Function.iterate_succ_apply]
    have hApos : 0 < A ∨ 0 < B := by
      by_contra! h
      have hge : 2 ≤ (step 2)^[t] (step 2 n) := by
        have aux (i x : ℕ) (hx : 2 ≤ x) : 2 ≤ (step 2)^[i] x := by
          induction i generalizing x with
          | zero => exact hx
          | succ i ih => exact ih _ (one_step hx).1
        exact aux _ _ hn'
      nlinarith [Nat.mul_pos hD (by omega : 0 < (step 2)^[t] (step 2 n))]
    refine ⟨A*a,A*b+d*B,D*d,by positivity,?_,?_,?_,?_,?_⟩
    · intro _
      rcases hApos with h | h <;> positivity
    · rw [pow_succ]; exact Nat.mul_le_mul hA ha
    · have hD2 : 1 ≤ D^2 := show 0 < D^2 by positivity
      have hd2 : d ≤ d^2 := by nlinarith [Nat.mul_le_mul_left d hd]
      calc
        A*b+d*B ≤ 2^t*d^2+d*(t*2^t*D^2) := Nat.add_le_add (Nat.mul_le_mul hA hbd) (Nat.mul_le_mul_left _ hbound)
        _ ≤ 2^t*d^2*D^2 + d^2*(t*2^t*D^2) := by
          exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hD2) (Nat.mul_le_mul_right _ hd2)
        _ ≤ (t+1)*2^(t+1)*(D*d)^2 := by
          rw [pow_succ 2 t]
          nlinarith only [Nat.zero_le ((t+1)*2^t*(D*d)^2)]
    · calc
        D*d*_ = d*(D*((step 2)^[t] (step 2 n))) := by ring
        _ = A*(d*step 2 n)+d*B := by rw [heq]; ring
        _ = _ := by rw [he]; ring
    · calc
        D*d*_ = d*(D*((step 2)^[t] (step 2 n))) := by ring
        _ ≤ d*(3^t*step 2 n) := Nat.mul_le_mul_left _ hsize
        _ = 3^t*(d*step 2 n) := by ring
        _ ≤ 3^t*(3*n) := Nat.mul_le_mul_left _ hs
        _ = _ := by rw [pow_succ]; ring

private theorem period_bound {t n : ℕ} (ht : 0 < t) (hn : 2 ≤ n)
    (h : (step 2)^[t] n = n) : n ≤ t*2^t*(3^t)^2 := by
  obtain ⟨A,B,D,_,hB,_,hb,he,hs⟩ := affine t n hn
  rw [h] at he hs
  have hd : D ≤ 3^t := Nat.le_of_mul_le_mul_right hs (by omega)
  have ha : A < D := by
    by_contra! h'
    have := Nat.mul_le_mul_right n h'
    have := hB ht
    omega
  have hsmall := Nat.mul_le_mul_right n (show A+1 ≤ D from ha)
  rw [Nat.add_mul,one_mul] at hsmall
  exact (show n ≤ B by omega).trans (hb.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd 2)))

/-- Every orbit of the multiplier-two map has a finite upper bound. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → ∃ M : ℕ, ∀ t : ℕ, (step 2)^[t] n ≤ M

/-- For each period, inspect only this finite interval and its first L iterates. -/
def H2 : Prop := ∀ L : ℕ, 0 < L → ∀ n : ℕ, 2 ≤ n → n ≤ L*2^L*(3^L)^2 →
    (step 2)^[L] n = n → ∃ t < L, (step 2)^[t] n = 4 ∨ (step 2)^[t] n = 5

theorem main : H1 → H2 → OMA.R_oeis_a399797_R1.H1 := by
  intro bounds cycles n hn
  obtain ⟨M,hM⟩ := bounds n hn
  let f : Fin (M+2) → Fin (M+1) := fun i => ⟨(step 2)^[i.val] n, by have := hM i.val; omega⟩
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hsame : (step 2)^[i.val] n = (step 2)^[j.val] n := congrArg Fin.val he
  have close (a b : ℕ) (hlt : a < b) (heq : (step 2)^[a] n = (step 2)^[b] n) :
      ∃ t, (step 2)^[t] n = 4 ∨ (step 2)^[t] n = 5 := by
    have hpos : 0 < b-a := by omega
    have hper : (step 2)^[b-a] ((step 2)^[a] n) = (step 2)^[a] n := by
      rw [← Function.iterate_add_apply, show b-a+a = b by omega, ← heq]
    have hge (j : ℕ) : 2 ≤ (step 2)^[j] n := by
      induction j with
      | zero => exact hn
      | succ j ih => rw [Function.iterate_succ_apply']; exact (one_step ih).1
    obtain ⟨s,_,hs⟩ := cycles _ hpos _ (hge a) (period_bound hpos (hge a) hper) hper
    exact ⟨s+a, by simpa only [Function.iterate_add_apply] using hs⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact close _ _ h hsame
  · exact close _ _ h hsame.symm

end OMA.R_oeis_a399797_R1_H1_R2
