import OMAReductions.R_oeis_a216240_R1
import Mathlib

/-! The elementary Chebyshev bounds suffice: at each fixed dilation k,
π(x/k) is eventually at least π(x)/(64k). Sum over a finite set of
small primes with sufficiently large reciprocal sum. -/

open OMA.R_oeis_a216240_R1 Real Filter
namespace SemiprimeCount

private theorem log_le_two_sqrt {t : ℝ} (ht : 0 < t) : log t ≤ 2 * √t := by
  have := log_le_sub_one_of_pos (sqrt_pos.mpr ht)
  rw [log_sqrt ht.le] at this
  linarith

private theorem pi_upper (x : ℕ) (hx : 2 ≤ x) :
    (Nat.primeCounting x : ℝ) * log x ≤ 8*x := by
  have hx' : 1 < (x : ℝ) := by exact_mod_cast (by omega : 1 < x)
  have h := Chebyshev.pi_le_log4_mul_div hx'
  rw [Nat.floor_natCast, log_sqrt (by positivity)] at h
  have hl := log_pos hx'
  have ha := log_le_two_sqrt (lt_trans zero_lt_one hx')
  have hb := mul_le_mul_of_nonneg_left ha (sqrt_nonneg (x:ℝ))
  have hc := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  have hd : log 4 * (x:ℝ) / (log x / 2) * log x = 2*log 4*x := by field_simp
  have he := mul_le_mul_of_nonneg_right h hl.le
  rw [add_mul,hd] at he
  nlinarith [sq_sqrt (by positivity : (0:ℝ)≤x),
    mul_le_mul_of_nonneg_right hc (by positivity : (0:ℝ)≤x)]

private theorem pi_lower (n : ℕ) (hn : 128 ≤ n) :
    (n : ℝ) ≤ 4*((Nat.primeCounting n : ℝ)*log n) := by
  have hn' : 128 ≤ (n : ℝ) := by exact_mod_cast hn
  have h := Chebyshev.pi_ge n
  have hl : 0 < log (n : ℝ) := log_pos (by linarith)
  have hlog := (div_le_iff₀ hl).mp h
  have hsmall := log_le_two_sqrt (show 0 < (n:ℝ)+1 by positivity)
  have hs := sq_sqrt (show 0 ≤ (n:ℝ)+1 by positivity)
  have hs' : √((n:ℝ)+1) ≤ (n:ℝ)/8 := by
    by_contra! bad
    nlinarith [mul_self_lt_mul_self (by positivity : (0:ℝ)≤(n:ℝ)/8) bad,
      mul_nonneg (sub_nonneg.mpr hn') (by positivity : (0:ℝ)≤n)]
  have h2 := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
  norm_num at h2
  nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ)≤n)]

private theorem dilation (x k : ℕ) (hk : 0 < k) (hx : 128*k ≤ x) :
    (Nat.primeCounting x : ℝ) ≤ 64*k*Nat.primeCounting (x/k) := by
  let n := x/k
  have hn : 128 ≤ n := (Nat.le_div_iff_mul_le hk).mpr hx
  have hnk := Nat.lt_mul_div_succ x hk
  have hxx : x ≤ 2*k*n := by dsimp [n] at *; nlinarith [Nat.mul_le_mul_left k (show 1 ≤ x/k by omega)]
  have hxx' : (x:ℝ) ≤ 2*k*n := by exact_mod_cast hxx
  have hx2 : 2 ≤ x := by nlinarith
  have hlog : 0 < log (x:ℝ) := log_pos (by exact_mod_cast (show 1<x by omega))
  have hle : log (n:ℝ) ≤ log (x:ℝ) := by
    apply log_le_log (by exact_mod_cast (show 0<n by omega))
    exact_mod_cast Nat.div_le_self x k
  apply (le_of_mul_le_mul_right (a := log (x:ℝ)) _ hlog)
  calc
    _ ≤ 8*(x:ℝ) := pi_upper x hx2
    _ ≤ 16*(k:ℝ)*n := by linarith
    _ ≤ 16*k*(4*((Nat.primeCounting n:ℝ)*log n)) := by
      gcongr
      exact pi_lower n hn
    _ ≤ 16*k*(4*((Nat.primeCounting n:ℝ)*log x)) := by gcongr
    _ = _ := by ring


/-- Ordered by size so square semiprimes appear once as well. -/
private def primePairs (bound : ℕ) : Set (ℕ × ℕ) :=
  {a | a.1.Prime ∧ a.2.Prime ∧ a.1 ≤ a.2 ∧ a.1*a.2 ≤ bound}

private def fiber (y : ℕ) (p : Nat.Primes) : Finset ℕ :=
  (y/p.val).primesLE \ p.val.primesLE

private theorem pair_bound (y : ℕ) (s : Finset Nat.Primes) :
    ∑ p ∈ s, Nat.primeCounting (y/p.val) ≤
      (primePairs y).ncard + ∑ p ∈ s, Nat.primeCounting p.val := by
  classical
  have hh : (s.sigma (fiber y)).card ≤ (primePairs y).ncard := by
    have h := Set.ncard_le_ncard_of_injOn (s := ((s.sigma (fiber y)) : Set (Σ _ : Nat.Primes, ℕ))) (t := primePairs y)
      (fun a : (Σ _ : Nat.Primes, ℕ) => (a.1.val,a.2)) (by
        intro a ha
        obtain ⟨_,hq⟩ := Finset.mem_sigma.mp ha
        obtain ⟨hq',hs⟩ := Finset.mem_sdiff.mp hq
        obtain ⟨hy,hprime⟩ := Nat.mem_primesLE.mp hq'
        have hlt : a.1.val < a.2 := by
          by_contra! h
          exact hs (Nat.mem_primesLE.mpr ⟨h,hprime⟩)
        exact ⟨a.1.property, hprime, hlt.le, by
          rw [mul_comm]; exact Nat.mul_le_of_le_div _ _ _ hy⟩) (by
        rintro ⟨⟨p,hp⟩,q⟩ _ ⟨⟨r,hr⟩,t⟩ _ h
        obtain ⟨rfl,rfl⟩ : p = r ∧ q = t := by simpa using h
        rfl) (by
        apply ((Set.finite_Iic y).prod (Set.finite_Iic y)).subset
        intro a ha
        rcases ha with ⟨hp,hq,_,h⟩
        exact ⟨(Nat.le_mul_of_pos_right _ hq.pos).trans h,
          (Nat.le_mul_of_pos_left _ hp.pos).trans h⟩)
    simpa only [Set.ncard_coe_finset] using h
  rw [Finset.card_sigma] at hh
  apply le_trans _ (Nat.add_le_add_right hh _)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p _
  have h := Finset.le_card_sdiff p.val.primesLE (y/p.val).primesLE
  rw [Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting] at h
  change _ ≤ (fiber y p).card at h
  omega

private theorem many_small_primes (b : ℝ) :
    ∃ s : Finset Nat.Primes, b < ∑ p ∈ s, (1:ℝ)/p.val := by
  by_contra! h
  exact Nat.Primes.not_summable_one_div (summable_of_sum_le (fun p => by positivity) h)

end SemiprimeCount

open SemiprimeCount in
theorem OMA.solution : OMA.R_oeis_a216240_R1.H2 := by
  intro d hd
  obtain ⟨s,hs⟩ := many_small_primes (128*d)
  let loss := ∑ p ∈ s, Nat.primeCounting p.val
  obtain ⟨t,ht⟩ := Filter.eventually_atTop.mp
    (Nat.tendsto_primeCounting.eventually_ge_atTop (loss+1))
  refine ⟨max t (∑ p ∈ s, 128*d*p.val), ?_⟩
  intro x hx
  have hπ := ht x ((le_max_left ..).trans hx)
  have hscale (p : Nat.Primes) (hp : p ∈ s) : 128*(d*p.val) ≤ x := by
    rw [← mul_assoc]
    exact (Finset.single_le_sum (f := fun r : Nat.Primes => 128*d*r.val)
      (fun _ _ => Nat.zero_le _) hp).trans ((le_max_right ..).trans hx)
  have each (p : Nat.Primes) (hp : p ∈ s) :
      ((Nat.primeCounting x : ℝ)/(64*d)) * (1/p.val) ≤ Nat.primeCounting (x/d/p.val) := by
    rw [Nat.div_div_eq_div_mul]
    have h := dilation x (d*p.val) (Nat.mul_pos hd p.property.pos) (hscale p hp)
    push_cast at h
    rw [mul_one_div]
    apply (div_le_iff₀ (by exact_mod_cast p.property.pos)).mpr
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [h]
  have hpos : 0 < Nat.primeCounting x := by omega
  have hs' := mul_lt_mul_of_pos_left hs
    (show (0:ℝ) < (Nat.primeCounting x : ℝ)/(64*d) by positivity)
  rw [Finset.mul_sum] at hs'
  have hsum := hs'.trans_le (Finset.sum_le_sum each)
  have eq : ((Nat.primeCounting x : ℝ)/(64*d))*(128*d) = 2*Nat.primeCounting x := by
    field_simp
    ring
  rw [eq] at hsum
  have hsumNat : 2*Nat.primeCounting x < ∑ p ∈ s, Nat.primeCounting (x/d/p.val) := by
    exact_mod_cast hsum
  change Nat.primeCounting x < (primePairs (x/d)).ncard
  have h := pair_bound (x/d) s
  dsimp [loss] at hπ
  omega
