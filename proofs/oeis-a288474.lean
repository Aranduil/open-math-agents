import OMAStatements.S_oeis_a288474
import Mathlib

/-!
# A288474: the positions of 0 in the 1-limiting word of 00 -> 0101, 1 -> 011

Based on @rleshner's proof of A288553 (PR #63870), as adapted in the earlier
A288474 solution. Here a prefix argument on the three one-step tiles gives
the bound p ≤ 3n. On the two-step tiles we only need the full-block errors.
-/
namespace Kimberling
open OMA.S_oeis_a288474 Filter

inductive Tile | a | b | c deriving DecidableEq, Repr
open Tile
/- agchua's coding from Left to Solve #28520. Occurrence and prefix lemmas below
adapt the common machinery of Robert Leshner's A287186 proof, #55511. -/
def sigma : Tile → List Tile | a => [c,c] | b => [c,b] | c => [a,b,b]
def dec : Tile → List Bool | a => [false,false] | b => [true] | c => [false,true]
def seed (odd : Bool) : Tile := if odd then c else a

def walk : ℕ → Tile → List Tile
  | 0, x => [x]
  | k+1, x => (sigma x).flatMap (walk k)
def tile (k : ℕ) (x : Tile) : List Bool := (walk k x).flatMap dec

lemma walk_add (k j : ℕ) (x : Tile) : walk (k+j) x=(walk k x).flatMap (walk j) := by
  induction k generalizing x with
  | zero => simp [walk]
  | succ k ih =>
    simp only [Nat.succ_add,walk,List.flatMap_assoc]
    congr 1; funext y; exact ih y

lemma tile_add (k j : ℕ) (x : Tile) : tile (k+j) x = (walk k x).flatMap (tile j) := by
  simp only [tile,walk_add,List.flatMap_assoc]; rfl

lemma walk_succ' (k : ℕ) (x : Tile) : walk (k+1) x=(walk k x).flatMap sigma := by
  rw [walk_add]; congr 1; funext y; cases y <;> rfl

lemma sr_tile (x : Tile) (v : List Bool) :
    replace (dec x ++ v)=(sigma x).flatMap dec ++ replace v := by cases x <;> rfl

lemma sr_dec (w : List Tile) : replace (w.flatMap dec)=(w.flatMap sigma).flatMap dec := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,List.flatMap_append,sr_tile,ih]

lemma iterate_dec (k : ℕ) (x : Tile) : replace^[k] (dec x)=tile k x := by
  induction k with
  | zero => simp [tile,walk]
  | succ k ih => rw [Function.iterate_succ_apply',ih]; exact (sr_dec (walk k x)).trans (by rw [tile,walk_succ'])

lemma source_even (k : ℕ) : stage false k=tile (2*k) a := by
  simpa [stage,dec] using iterate_dec (2*k) a
lemma source_odd (k : ℕ) : stage true k=tile (2*k) c++tile (2*k) c := by
  change replace^[2*k+1] (dec a)=_
  rw [iterate_dec];simp [tile,walk,sigma]

lemma even_a (k : ℕ) : tile (2*(k+1)) a=
    tile (2*k) a++tile (2*k) b++tile (2*k) b++tile (2*k) a++tile (2*k) b++tile (2*k) b := by
  rw [Nat.mul_add,Nat.mul_one,Nat.add_comm (2*k) 2,tile_add]
  simp [walk,sigma,List.append_assoc]
lemma even_b (k : ℕ) : tile (2*(k+1)) b=
    tile (2*k) a++tile (2*k) b++tile (2*k) b++tile (2*k) c++tile (2*k) b := by
  rw [Nat.mul_add,Nat.mul_one,Nat.add_comm (2*k) 2,tile_add]
  simp [walk,sigma,List.append_assoc]
lemma even_c (k : ℕ) : tile (2*(k+1)) c=
    tile (2*k) c++tile (2*k) c++tile (2*k) c++tile (2*k) b++tile (2*k) c++tile (2*k) b := by
  rw [Nat.mul_add,Nat.mul_one,Nat.add_comm (2*k) 2,tile_add]
  simp [walk,sigma,List.append_assoc]
lemma smaller (o : Bool) (k : ℕ) : (tile (2*k) (seed o)).IsPrefix (stage o k) := by
  cases o <;> simp [source_even,source_odd,seed]
lemma larger (o : Bool) (k : ℕ) : (stage o k).IsPrefix (tile (2*(k+1)) (seed o)) := by
  cases o <;> simp [source_even,source_odd,seed,even_a,even_c,List.append_assoc]
lemma stage_prefix (o : Bool) {k l : ℕ} (h : k ≤ l) : (stage o k).IsPrefix (stage o l) := by
  induction l, h using Nat.le_induction with
  | base => exact ⟨[],by simp⟩
  | succ l _ ih => exact ih.trans ((larger o l).trans (smaller o (l+1)))

lemma counts_grow (o bit : Bool) (k : ℕ) : k+1 ≤ (stage o (k+1)).count bit := by
  induction k with
  | zero => cases o <;> cases bit <;> decide
  | succ k ih =>
    cases o <;> simp only [source_odd,source_even] at ih ⊢
    · rw [even_a];simp only [List.count_append];omega
    · rw [even_c];simp only [List.count_append] at ih ⊢;omega
lemma split_count (w : List Bool) (bit : Bool) (n : ℕ)
    (hn : 0 < n) (hc : n ≤ w.count bit) :
    ∃ u v, w = u ++ bit :: v ∧ n = u.count bit + 1 := by
  induction w generalizing n with
  | nil => simp at hc; omega
  | cons x xs ih =>
    by_cases hx : x = bit
    · subst x
      have hcount : (bit :: xs).count bit = xs.count bit + 1 := by simp
      by_cases h : n = 1
      · exact ⟨[], xs, rfl, by simpa using h⟩
      · obtain ⟨u,v, hu, hv⟩ := ih (n-1) (by omega) (by omega)
        exact ⟨bit::u, v, by simp [hu], by simp; omega⟩
    · have hcount : (x :: xs).count bit = xs.count bit := by simp [hx]
      obtain ⟨u,v, hu, hv⟩ := ih n hn (by omega)
      exact ⟨x::u, v, by simp [hu], by simpa [hx] using hv⟩




lemma position_hit {n : ℕ} (hn : 0<n) :
    Occurs true false n (position true false n) := by
  refine Nat.sInf_mem (s := {p | Occurs true false n p}) ?_
  obtain ⟨u,v,he,hc⟩ := split_count (stage true (n+1)) false n hn
    (by have := counts_grow true false n; omega)
  exact ⟨u.length+1,n+1,u,v,he,hc,rfl⟩

-- Each prefix consists of whole tiles and one partial tile.
lemma lift_prefix (k : ℕ) (P : ℕ → ℕ → Prop)
    (partialTile : ∀ t u, u <+: tile k t → P u.length (u.count false))
    (step : ∀ t p n, P p n → P ((tile k t).length+p) ((tile k t).count false+n))
    {n : ℕ} (hn : 0<n) : P (position true false n) n := by
  obtain ⟨l,u,v,he,hc,hp⟩ := position_hit hn
  have h : u++[false] <+: stage true (l+k) :=
    (show u++[false] <+: stage true l from ⟨v,by simp [he]⟩).trans
      (stage_prefix true (Nat.le_add_right l k))
  change u++[false] <+: replace^[2*(l+k)+1] (dec a) at h
  rw [iterate_dec,show 2*(l+k)+1=2*l+k+1+k by omega,tile_add] at h
  suffices aux : ∀ (w : List Tile) (x : List Bool), x <+: w.flatMap (tile k) →
      P x.length (x.count false) by
    rw [hp,hc];simpa using aux _ _ h
  intro w
  induction w with
  | nil =>
    rintro x ⟨y,h⟩
    simp at h
    exact partialTile a x (by simp [h.1])
  | cons t w ih =>
    rintro x ⟨y,h⟩
    rw [List.flatMap_cons] at h
    rcases List.append_eq_append_iff.mp h with ⟨z,hz,_⟩|⟨z,rfl,hz⟩
    · exact partialTile t x ⟨z,hz.symm⟩
    · simpa using step t _ _ (ih z ⟨y,hz.symm⟩)

lemma band {n : ℕ} (hn : 0<n) : 1 ≤ ratio true false n ∧ ratio true false n ≤ 3 := by
  have h : n ≤ position true false n ∧ position true false n ≤ 3*n := by
    apply lift_prefix 1 (fun p i => i ≤ p ∧ p ≤ 3*i) _ _ hn
    · rintro t u ⟨v,h⟩
      have ht : ∀ i ∈ Finset.range 5, let w := (tile 1 t).take i
                                     w.count false ≤ w.length ∧ w.length ≤ 3*w.count false := by
        cases t <;> decide
      have le : (tile 1 t).length ≤ 4 := by cases t <;> decide
      have hw := ht u.length (by simp at le ⊢;rw [←h,List.length_append] at le;omega)
      simpa [←h] using hw
    · intro t p i hi
      have ht : (tile 1 t).count false ≤ (tile 1 t).length ∧
        (tile 1 t).length ≤ 3*(tile 1 t).count false := by cases t <;> decide
      omega
  have hp : (0:ℝ)<n := by positivity
  rw [ratio,le_div_iff₀ hp,div_le_iff₀ hp,one_mul]
  exact_mod_cast h

noncomputable section
lemma root_exists : ∃ l : ℝ, 23429/10000 ≤ l ∧ l ≤ 23430/10000 ∧ l^3=l^2+4*l-2 := by
  let f (x : ℝ) := x^3-x^2-4*x+2
  have h := intermediate_value_Icc (f:=f) (a:=23429/10000) (b:=23430/10000) (by norm_num) (by fun_prop)
  obtain ⟨l,hl,e⟩ := h (show (0:ℝ) ∈ Set.Icc (f (23429/10000)) (f (23430/10000)) by norm_num [f])
  exact ⟨l,hl.1,hl.2,by dsimp [f] at e;linarith⟩

def disc (l : ℝ) (w : List Bool) : ℝ := l*(w.count false)-w.length
lemma disc_append (l : ℝ) (u v : List Bool) : disc l (u++v)=disc l u+disc l v := by
  simp only [disc,List.count_append,List.length_append,Nat.cast_add];ring
def weight (l : ℝ) (k : ℕ) (t : Tile) := disc l (tile (2*k) t)

lemma weight_step (l : ℝ) (k : ℕ) :
    weight l (k+1) a=2*weight l k a+4*weight l k b ∧
    weight l (k+1) b=weight l k a+3*weight l k b+weight l k c ∧
    weight l (k+1) c=4*weight l k c+2*weight l k b := by
  simp only [weight,even_a,even_b,even_c,disc_append];constructor <;> (try constructor) <;> ring

lemma plane {l : ℝ} (lc : l^3=l^2+4*l-2) (k : ℕ) :
    (l-1)*weight l k a+2*l*weight l k b+l*(l-1)*weight l k c=0 := by
  induction k with
  | zero => norm_num [weight,disc,tile,walk,dec,List.count_cons];linear_combination lc
  | succ k ih =>
    obtain ⟨A,B,C⟩ := weight_step l k
    rw [A,B,C];linear_combination l^2*ih-(weight l k a+2*weight l k b+l*weight l k c)*lc

lemma cone {l A B C : ℝ} (lo : 23429/10000 ≤ l) (hi : l ≤ 23430/10000)
    (wa : 0 ≤ A) (wb : 0 ≤ B) (pl : (l-1)*A+2*l*B+l*(l-1)*C=0) :
    C ≤ -B ∧ -(A/2+8*B/5) ≤ C := by
  have lp : 0<l := by linarith
  have lq : 0<l-1 := by linarith
  have w : C= -(A/l+(2/(l-1))*B) := by field_simp;linear_combination pl
  have u : 1/l ≤ 1/2 := (div_le_iff₀ lp).mpr (by linarith)
  have v : 2/(l-1) ≤ 8/5 := (div_le_iff₀ lq).mpr (by linarith)
  have vv : 1 ≤ 2/(l-1) := (le_div_iff₀ lq).mpr (by linarith)
  have uu : 0 ≤ 1/l := by positivity
  rw [w];change -(A/l+2/(l-1)*B) ≤ -B ∧ _ 
  rw [div_eq_mul_one_div A l]
  constructor <;> nlinarith [mul_nonneg wa uu,mul_le_mul_of_nonneg_left u wa,
    mul_le_mul_of_nonneg_right vv wb,mul_le_mul_of_nonneg_right v wb]

lemma length_growth (k : ℕ) (t : Tile) : 5^k ≤ (tile (2*k) t).length := by
  induction k generalizing t with
  | zero => cases t <;> decide
  | succ k ih =>
    have ha:=ih a;have hb:=ih b;have hc:=ih c
    cases t <;> simp only [even_a,even_b,even_c,List.length_append,pow_succ] <;> omega

lemma small {l : ℝ} (lo : 23429/10000 ≤ l) (hi : l ≤ 23430/10000) (lc : l^3=l^2+4*l-2)
    (e : ℝ) (ep : 0<e) : ∃ k : ℕ, ∀ t, |weight l k t| ≤ e*(tile (2*k) t).length := by
  have bound (j : ℕ) : 0 ≤ weight l (j+1) b ∧ 2*weight l (j+1) b ≤ weight l (j+1) a ∧
      weight l (j+1) a ≤ 4^(j+1) := by
    induction j with
    | zero => norm_num [weight,disc,tile,walk,sigma,dec,List.count_cons];constructor <;> (try constructor) <;> linarith
    | succ j ih =>
      obtain ⟨cu,cl⟩ := cone lo hi (by linarith : 0 ≤ weight l (j+1) a) ih.1 (plane lc (j+1))
      obtain ⟨A,B,_⟩ := weight_step l (j+1)
      rw [A,B,pow_succ _ (j+1)]
      constructor <;> (try constructor) <;> linarith
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one (show 0<e/2 by positivity) (show (4/5:ℝ)<1 by norm_num)
  have hs := (pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤4/5) (by norm_num) (Nat.le_succ j)).trans hj.le
  rw [div_pow,div_le_iff₀ (by positivity),Nat.succ_eq_add_one] at hs
  have h := bound j
  obtain ⟨cu,cl⟩ := cone lo hi (by linarith : 0 ≤ weight l (j+1) a) h.1 (plane lc (j+1))
  refine ⟨j+1,fun t => ?_⟩
  have hl : (5:ℝ)^(j+1) ≤ (tile (2*(j+1)) t).length := by exact_mod_cast length_growth _ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl ep.le)
  cases t <;> rw [abs_le] <;> constructor <;> linarith

def tileBound (k : ℕ) := (tile k a).length+(tile k b).length+(tile k c).length

lemma max_length (k : ℕ) (t : Tile) : (tile k t).length  ≤  tileBound k := by
  cases t <;> unfold tileBound <;> omega

lemma ratio_limit {l : ℝ} (lo : 23429/10000 ≤ l) (hi : l ≤ 23430/10000) (lc : l^3=l^2+4*l-2) :
    Tendsto (ratio true false) atTop (nhds l) := by
  apply Metric.tendsto_atTop.mpr; intro e ep
  obtain ⟨k,h⟩ := small lo hi lc (e/6) (by positivity)
  let C := (1+|l|)*tileBound (2*k)
  obtain ⟨N,hN⟩ := exists_nat_gt (C/(e/2))
  refine ⟨N+1,fun n hn => ?_⟩
  have np : 0<n := by omega
  have nr : 0<(n:ℝ) := by positivity
  have sm := (div_lt_iff₀ (by positivity : 0<e/2)).mp (hN.trans_le (Nat.cast_le.mpr (by omega : N ≤ n)))
  have big := (div_le_iff₀ nr).mp (band np).2
  have hh : |l*n-position true false n| ≤ e/6*position true false n+C := by
    refine lift_prefix (2*k) (fun p i => |l*i-p| ≤ e/6*p+C) ?_ ?_ np
    · intro t u hu
      refine (abs_sub _ _).trans (le_trans ?_ (le_add_of_nonneg_left (by positivity)))
      rw [abs_mul,abs_of_nonneg (a := (u.length:ℝ)) (by positivity),abs_of_nonneg (a := ((u.count false):ℝ)) (by positivity)]
      have hu' := hu.length_le.trans (max_length (2*k) t)
      unfold C
      rw [add_mul,one_mul,add_comm]
      gcongr
      exact List.count_le_length.trans hu'
    · intro t p i ih
      push_cast
      rw [show l*((↑((tile (2*k) t).count false):ℝ)+i)-(((tile (2*k) t).length:ℝ)+p)=
          weight l k t+(l*i-p) by unfold weight disc;ring]
      exact (abs_add_le ..).trans (by linarith [h t])
  change dist ((position true false n:ℝ)/n) l < e
  rw [Real.dist_eq,div_sub' nr.ne',mul_comm (n:ℝ) l,abs_div,abs_of_pos nr,div_lt_iff₀ nr,abs_sub_comm]
  linarith [mul_le_mul_of_nonneg_left big ep.le]

end
end Kimberling
open Kimberling in
theorem OMA.solution : type_of% @OMA.S_oeis_a288474.main := by
  obtain ⟨l,lo,hi,lc⟩ := root_exists
  refine ⟨l,⟨by linarith,by linarith⟩,ratio_limit lo hi lc,fun n hn => ?_⟩
  constructor <;> linarith [band hn]
