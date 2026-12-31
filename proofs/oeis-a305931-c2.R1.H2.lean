import OMAReductions.R_oeis_a305931_c2_R1

namespace ThirdPowers

lemma linear (x b c q : ℕ) :
    x * (1 + b*c)^q ≡ x + b*(x*c*q) [MOD b*b] := by
  induction q with
  | zero => simp [Nat.ModEq]
  | succ q ih =>
    rw [pow_succ, ← mul_assoc]
    refine (ih.mul_right (1+b*c)).trans ?_
    rw [show (x+b*(x*c*q))*(1+b*c) =
      x + b*(x*c*(q+1)) + (b*b)*(x*c*q*c) by ring]
    exact Nat.add_mul_mod_self_left _ _ _

lemma reconstruct (x y b c q u : ℕ) (hb : 1 < b) (hq : q < b)
    (hu : (x*c)*u % b = 1) (hy : y = x * (1+b*c)^q) :
    y % b = x % b ∧ q = (b-((x/b)*u)%b + (y/b%b)*u) % b := by
  have h := linear x b c q
  rw [← hy] at h
  have hb' : 0 < b := by omega
  constructor
  · exact (h.of_dvd (dvd_mul_right b b)).trans (show x + b*(x*c*q) ≡ x [MOD b] from
      Nat.add_mul_mod_self_left _ _ _)
  have hdiv : y/b%b = (x/b+x*c*q)%b := by
    rw [← Nat.mod_mul_right_div_self y b b, h, Nat.mod_mul_right_div_self,
      Nat.add_mul_div_left _ _ hb']
  have hj : (y/b%b)*u ≡ (x/b)*u + q [MOD b] := by
    rw [hdiv]
    apply ((Nat.mod_modEq (x/b+x*c*q) b).mul_right u).trans
    rw [show (x/b+x*c*q)*u = x/b*u + (x*c*u)*q by ring]
    have hh : x*c*u ≡ 1 [MOD b] := by
      rw [Nat.ModEq, hu, Nat.mod_eq_of_lt hb]
    simpa only [one_mul] using (hh.mul_right q).add_left (x/b*u)
  let a := x/b*u
  have ht : b - a%b + a ≡ 0 [MOD b] := by
    apply ((Nat.mod_modEq a b).symm.add_left (b-a%b)).trans
    rw [Nat.sub_add_cancel (Nat.mod_lt a hb').le]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl b)
  have hz : b - a%b + (y/b%b)*u ≡ q [MOD b] := by
    refine (hj.add_left (b-a%b)).trans ?_
    rw [← add_assoc]
    simpa only [zero_add] using ht.add_right q
  exact (Nat.mod_eq_of_lt hq).symm.trans hz.symm

end ThirdPowers

theorem OMA.solution : OMA.R_oeis_a305931_c2_R1.H2 := by
  intro m r z
  dsimp only
  intro hz
  let b := 10^(m+4)
  let t := 500*10^m
  have hb : 1 < b := Nat.one_lt_pow (by omega) (by decide)
  have ht : 3^t / b = 1 + 10*z := by
    change 3^t = 1 + b*(1+10*z) at hz
    rw [hz, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hb, zero_add]
  have hc : Nat.Coprime (3^r*(3^t/b)) b := by
    rw [ht]
    have h : Nat.Coprime (1+10*z) 10 :=
      (Nat.coprime_add_mul_left_left 1 10 z).mpr (Nat.coprime_one_left 10)
    exact (((by decide : Nat.Coprime 3 10).pow_left r).mul_left h).pow_right (m+4)
  obtain ⟨u,hu,hv⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc hb
  refine ⟨u,hu,hv,?_⟩
  intro q hq
  apply ThirdPowers.reconstruct (3^r) (3^(r+t*q)) b (3^t/b) q u hb hq hv
  rw [pow_add, pow_mul, ht]
  exact congrArg (fun w : ℕ => 3^r*w^q) hz
