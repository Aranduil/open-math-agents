import OMAReductions.R_mo_507228_c2_R1
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

-- Reduction mo-507228-c2.R1.H1.R2 of step mo-507228-c2.R1.H1
-- Credit: @scottypotty62-sketch with OpenAI Codex
-- Source: https://mathoverflow.net/questions/507228

/-!
# The uniform tail and finite covers with pairwise cancellation

The uniform large-length construction starts at 4096. Below this
cutoff it suffices to cover a finite window at each length. Each row
may choose its own coefficients and stride. When two coefficients
share a factor c, only the two reduced coefficients times the distance
between sites have to divide that stride. For instance, weights 6 and
10 at distance 1 allow stride 15 by cancelling 2.

A shift by the stride preserves every pairwise gcd of the weighted
entries. The product divided by the LCM is therefore unchanged.
Since the weights are constant, the LCM stays equal to the product
of the consecutive unweighted entries. The represented sum advances
by the stride times the total weight. Requiring this increment to
divide the common window length lets each row cover its entire class.

The parent reduction is due to @bigdegenenergy. The gcd and shift
arguments adapt our mo-507228-c2.R2 work, following Yizhi Jiao's
mo-507228.R1 and project note 514696. Earlier progression methods
include @dzako, @xup5, @Falcury, @moussan and @yxchen-leo.
See also @Valdemar1703's mo-507228-c2.R1.H1.R1 for a different split
using rounding on nested pairs. The cutoff here comes from the
ranked exterior site construction in Scott Patterson's public release
https://github.com/scottypotty62-sketch/sun-consecutive-lcm .
-/

namespace OMA.R_mo_507228_c2_R1_H1_R2

open Finset OMA.S_mo_507228_c2
open scoped BigOperators

private lemma gcd_lcm_nat {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    a.gcd (b.lcm c) = (a.gcd b).lcm (a.gcd c) := by
  have ab : a.gcd b ≠ 0 := Nat.gcd_ne_zero_left ha
  have ac : a.gcd c ≠ 0 := Nat.gcd_ne_zero_left ha
  have bc := Nat.lcm_ne_zero hb hc
  apply Nat.eq_of_factorization_eq' (Nat.gcd_ne_zero_left ha) (Nat.lcm_ne_zero ab ac)
  rw [Nat.factorization_gcd ha bc, Nat.factorization_lcm hb hc,
    Nat.factorization_lcm ab ac, Nat.factorization_gcd ha hb, Nat.factorization_gcd ha hc]
  ext p
  simp only [Finsupp.inf_apply, Finsupp.sup_apply]
  exact inf_sup_left (a.factorization p) (b.factorization p) (c.factorization p)

private lemma gcd_fin_lcm {ι : Type*} (s : Finset ι) (x : ι → ℕ)
    (a : ℕ) (ha : a ≠ 0) (hx : ∀ i, x i ≠ 0) :
    a.gcd (s.lcm x) = s.lcm (fun i => a.gcd (x i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [lcm_insert,lcm_insert]
    change a.gcd ((x j).lcm (s.lcm x)) = (a.gcd (x j)).lcm _
    rw [gcd_lcm_nat ha (hx j) (lcm_ne_zero_iff.mpr (fun i _ => hx i)),ih]

/-- The quotient of a product by its LCM is determined by the pairwise gcds. -/
private lemma cross_lcm {ι : Type*} (s : Finset ι) (x y : ι → ℕ)
    (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    (pairs : ∀ i j, i ≠ j → (x i).gcd (x j) = (y i).gcd (y j)) :
    (∏ i ∈ s, x i) * s.lcm y = (∏ i ∈ s, y i) * s.lcm x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hcommon : (x j).gcd (s.lcm x) = (y j).gcd (s.lcm y) := by
      rw [gcd_fin_lcm s x _ (hx j) hx, gcd_fin_lcm s y _ (hy j) hy]
      apply Finset.lcm_congr rfl
      intro i hi
      exact pairs j i (fun h => hj (h ▸ hi))
    let g := (x j).gcd (s.lcm x)
    have xmul : g * (x j).lcm (s.lcm x) = x j * s.lcm x := Nat.gcd_mul_lcm _ _
    have ymul : g * (y j).lcm (s.lcm y) = y j * s.lcm y := by
      dsimp [g]; rw [hcommon,Nat.gcd_mul_lcm]
    rw [prod_insert hj,prod_insert hj,lcm_insert,lcm_insert]
    change x j * (∏ i ∈ s, x i) * (y j).lcm (s.lcm y) =
      y j * (∏ i ∈ s, y i) * (x j).lcm (s.lcm x)
    apply Nat.mul_left_cancel (show 0 < g from Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (hx j)))
    calc
      _ = x j * (∏ i ∈ s, x i) * (g * (y j).lcm (s.lcm y)) := by ring
      _ = x j * y j * ((∏ i ∈ s, x i) * s.lcm y) := by rw [ymul]; ring
      _ = x j * y j * ((∏ i ∈ s, y i) * s.lcm x) := by rw [ih]
      _ = y j * (∏ i ∈ s, y i) * (g * (x j).lcm (s.lcm x)) := by rw [xmul]; ring
      _ = _ := by ring

/-- A common factor of two scaled entries divides the determinant of their
two linear polynomials. -/
private lemma gcd_scaled_bound (a b r i j : ℕ) (h : i ≤ j) :
    (a*(r+i)).gcd (b*(r+j)) ∣ a*b*(j-i) := by
  let g := (a*(r+i)).gcd (b*(r+j))
  have hi : g ∣ b*(a*(r+i)) := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
  have hj : g ∣ a*(b*(r+j)) := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
  have eqn : a*(b*(r+j)) = b*(a*(r+i))+a*b*(j-i) := by
    have eqj : r+j = (r+i)+(j-i) := by omega
    rw [eqj]; ring
  rw [eqn] at hj
  exact (Nat.dvd_add_right hi).mp hj

private lemma gcd_mod_stable {x y x' y' C : ℕ}
    (h : x ≡ x' [MOD C]) (h' : y ≡ y' [MOD C])
    (g : x.gcd y ∣ C) (g' : Nat.gcd x' y' ∣ C) : x.gcd y = Nat.gcd x' y' := by
  have part {a b c d : ℕ} (u : a ≡ c [MOD C]) (v : b ≡ d [MOD C]) (e : a.gcd b ∣ C) :
      a.gcd b ∣ c.gcd d := by
    apply Nat.dvd_gcd
    · apply Nat.modEq_zero_iff_dvd.mp
      exact ((u.of_dvd e).symm.trans (Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_left a b)))
    · apply Nat.modEq_zero_iff_dvd.mp
      exact ((v.of_dvd e).symm.trans (Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_right a b)))
  exact Nat.dvd_antisymm (part h h' g) (part h.symm h'.symm g')

private lemma periodic_pair (a b r d t i j : ℕ) (hij : i ≤ j)
    (had : a*(j-i) ∣ d) (hbd : b*(j-i) ∣ d) :
    (a*(r+i)).gcd (b*(r+j)) = (a*(r+d*t+i)).gcd (b*(r+d*t+j)) := by
  let C := a*b*(j-i)
  have ha : C ∣ a*d*t := by
    have h := Nat.mul_dvd_mul_left a hbd
    exact dvd_mul_of_dvd_left (by simpa [C,Nat.mul_assoc] using h) _
  have hb : C ∣ b*d*t := by
    have h := Nat.mul_dvd_mul_left b had
    exact dvd_mul_of_dvd_left (by simpa [C,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h) _
  have move (v z : ℕ) (hd : C ∣ v*d*t) :
      v*(r+z) ≡ v*(r+d*t+z) [MOD C] := by
    have h := (Nat.ModEq.refl (v*(r+z))).add (Nat.modEq_zero_iff_dvd.mpr hd).symm
    convert h using 1 <;> ring
  exact gcd_mod_stable (move a i ha) (move b j hb)
    (gcd_scaled_bound a b r i j hij) (gcd_scaled_bound a b (r+d*t) i j hij)

/-- A common factor of the two coefficients can be removed before
testing the shift. The common factor is allowed to depend on the pair. -/
theorem reduced_pair (a b r d t i j : ℕ) (hij : i ≤ j)
    (step : ∃ c u v : ℕ, a = c*u ∧ b = c*v ∧
      u*(j-i) ∣ d ∧ v*(j-i) ∣ d) :
    (a*(r+i)).gcd (b*(r+j)) = (a*(r+d*t+i)).gcd (b*(r+d*t+j)) := by
  obtain ⟨c,u,v,e,f,hu,hv⟩ := step
  simp only [e, f, Nat.mul_assoc c u, Nat.mul_assoc c v, Nat.gcd_mul_left]
  exact congrArg (fun z => c*z) (periodic_pair u v r d t i j hij hu hv)

/-- Lift one certified block using its own shift. -/
private lemma scaled_progression {k : ℕ} (a : Fin k → ℕ) {r d : ℕ}
    (apos : ∀ i, 0 < a i) (rpos : 0 < r)
    (step : ∀ i j : Fin k, i < j →
      ∃ c u v : ℕ, a i = c*u ∧ a j = c*v ∧
        u*(j.val-i.val) ∣ d ∧ v*(j.val-i.val) ∣ d)
    (base : univ.lcm (fun i => a i*(r+i.val)) = ∏ i : Fin k, (r+i.val))
    (t : ℕ) :
    ∃ R : ℕ, 0 < R ∧
      (∑ i, a i*(R+i.val)) = (∑ i, a i*(r+i.val)) + ((∑ i, a i)*d)*t ∧
      univ.lcm (fun i => a i*(R+i.val)) = ∏ i : Fin k, (R+i.val) := by
  classical
  let x (i : Fin k) := a i*(r+i.val)
  let R := r+d*t
  let y (i : Fin k) := a i*(R+i.val)
  have xpos (i : Fin k) : 0 < x i := Nat.mul_pos (apos i) (by omega)
  have ypos (i : Fin k) : 0 < y i := Nat.mul_pos (apos i) (by dsimp [R]; omega)
  have pair (i j : Fin k) (h : i < j) : (x i).gcd (x j) = (y i).gcd (y j) :=
    reduced_pair (a i) (a j) r d t i j h.le (step i j h)
  have pairs (i j : Fin k) (h : i ≠ j) : (x i).gcd (x j) = (y i).gcd (y j) := by
    rcases lt_or_gt_of_ne h with hlt | hgt
    · exact pair i j hlt
    · simpa only [Nat.gcd_comm] using pair j i hgt
  have h := cross_lcm univ x y (fun i => (xpos i).ne') (fun i => (ypos i).ne') pairs
  have ex : (∏ i, x i) = (∏ i, a i)*(∏ i : Fin k, (r+i.val)) := Finset.prod_mul_distrib
  have ey : (∏ i, y i) = (∏ i, a i)*(∏ i : Fin k, (R+i.val)) := Finset.prod_mul_distrib
  change univ.lcm x = _ at base
  rw [ex,ey,base] at h
  refine ⟨R,by dsimp [R]; omega,?_,?_⟩
  · change (∑ i, y i) = _
    have eqn (i : Fin k) : y i = a i*(r+i.val) + a i*(d*t) := by dsimp [y,R]; ring
    simp_rw [eqn,Finset.sum_add_distrib,← Finset.sum_mul]
    ring
  · change univ.lcm y = _
    have pos : 0 < ∏ i, x i := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => (xpos i).ne'))
    rw [ex] at pos
    apply Nat.mul_left_cancel pos
    calc
      _ = _ := h
      _ = _ := by ring

/-- Uniform construction for all lengths at least 4096. -/
def H1 : Prop := ∀ k n : ℕ, 4096 ≤ k → k.factorial ≤ n → sumWithLcm k n

/-- Finite windows with a separate reduced stride test for each pair.
The window length may be any divisor of the displayed bound. -/
def H2 : Prop := ∀ k : ℕ, 11 ≤ k → k < 4096 →
    let L := (Icc 1 (k-1).factorial).lcm id
    ∃ W : ℕ, 0 < W ∧ W ∣ L * (L * (Icc 1 (k-1)).lcm id) ∧
      ∀ m : ℕ, k.factorial ≤ m → m < k.factorial + W →
        ∃ r d : ℕ, 0 < r ∧ ∃ a : Fin k → ℕ,
          (∀ i, 0 < a i) ∧ (∑ i, a i)*d ∣ W ∧
          (∀ i j : Fin k, i < j → ∃ c u v : ℕ, a i = c*u ∧ a j = c*v ∧
            u*(j.val-i.val) ∣ d ∧ v*(j.val-i.val) ∣ d) ∧
          (∑ i, a i*(r+i.val)) = m ∧
          univ.lcm (fun i => a i*(r+i.val)) = ∏ i : Fin k, (r+i.val)

/-- Lift the representative with the same residue above the lower endpoint. -/
theorem finite_tail (rows : H2) (k n : ℕ) (hk : 11 ≤ k) (hi : k < 4096)
    (hn : k.factorial ≤ n) : sumWithLcm k n := by
  obtain ⟨W,hw,_,window⟩ := rows k hk hi
  let m := k.factorial + (n-k.factorial)%W
  have hm : m < k.factorial + W := Nat.add_lt_add_left (Nat.mod_lt _ hw) _
  obtain ⟨r,d,hr,a,ha,hd,step,base,hl⟩ := window m (Nat.le_add_right _ _) hm
  obtain ⟨u,hu⟩ := hd
  obtain ⟨R,hR,total,hL⟩ := scaled_progression a ha hr step hl
    (u*((n-k.factorial)/W))
  refine ⟨R,hR,fun i => a i*(R+i.val),fun i => Nat.mul_pos (ha i) (by omega),
    total.trans ?_,hL⟩
  rw [base, ← Nat.mul_assoc, ← hu]
  have he := Nat.mod_add_div (n-k.factorial) W
  dsimp [m]
  omega

theorem main : H1 → H2 → OMA.R_mo_507228_c2_R1.H1 := by
  intro large rows k n hk hn
  have low := single_le_sum (f := fun i : ℕ => k.factorial / i.factorial)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : 0 < k))
  have start : k.factorial ≤ n := by simpa using low.trans hn.le
  rcases le_or_gt 4096 k with h | h
  · exact large k n h start
  · exact finite_tail rows k n hk h start

end OMA.R_mo_507228_c2_R1_H1_R2
