import OMAStatements.S_oeis_a332918
open List (sum_cons sum_nil)
namespace BinaryBalls
open OMA.S_oeis_a332918 PowerSeries
private def masks : Array ℕ := #[1,273,530,290,545,4369,8786,9506,6817,5202,10308,9636,6786,5442,10836,9348,6306,5457,10770,8610,4641,13394,14978,13634,14498,13649,10834,9634,15009,9380,14466,8260,8,1160,10244,13636,10840,9352,14500,13378,9604,10820,13396,10312,9640,14980,9220,2120,8324,10324,13380,10328,8328,12452,136,8196,0,9224,2112,1032,10760,14340,13400,10304,9632,14984,12356,8280,13572,10824,14468,10248,9608,14852,8360,12420,8264,1152,13640,10832,9344,14504,13316,9480,2056,72,12372,9384,12292,12376,8256,9376,14472,8200,64,2048,10240,13320,9472,14856,8352,12424,13632,14496,13384,9600,1024,13576,10816,9216,12360,8272,8320,12456,128,10752,14344,13392,14976,10320,8192,13376,12448,12296,13568,14336,12352,14464,14848,12368,12416,13312,12288]
private def group : Array ℕ := #[0,0,1,1,0,0,1,1,0,2,3,4,2,2,4,3,2,0,1,1,0,2,2,2,2,0,1,1,0,5,6,7,8,9,7,10,4,9,10,6,5,5,10,9,4,10,7,9,7,5,11,5,12,13,12,14,15,12,9,12,13,7,10,9,4,10,7,13,13,5,11,12,5,13,13,7,12,9,10,4,9,10,7,13,12,12,13,5,14,13,12,5,11,8,12,12,12,7,13,13,13,7,10,10,11,5,12,13,5,12,7,13,12,13,12,13,7,10,10,5,8,11,13,14,13,7,7,11,13,13,7,7,14]
private def dest : Array ℕ := #[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,5,6,7,8,21,10,11,22,23,14,15,24,25,26,27,28,21,10,29,30,31,32,33,34,35,36,37,38,39,10,40,22,23,41,15,30,42,43,44,45,46,47,32,48,39,49,15,24,25,26,27,28,21,10,11,22,23,14,15,24,17,18,19,20,21,10,29,30,39,10,40,22,23,41,15,30,39,49,15,24,25,26,27,28,21,10,11,22,23,14,15,24,25,26,27,28,50,51,52,53,39,10,15,30,31,32,54,55,32,56,56,32,57,58,56,52,55,32,59,34,35,60,37,61,62,63,64,65,57,58,56,52,66,67,37,38,39,10,15,30,68,69,57,70,50,71,72,73,42,43,74,75,76,56,77,71,78,79,80,81,82,43,83,45,46,84,32,55,76,56,77,71,55,85,32,48,86,76,87,70,50,71,52,88,89,90,91,92,93,94,56,52,66,67,52,53,93,94,56,52,55,32,32,55,56,56,56,56,57,95,56,93,90,56,77,96,57,95,56,93,97,96,98,99,88,93,57,61,62,63,100,101,90,56,77,96,102,79,80,103,97,63,98,65,66,93,52,88,89,90,100,101,68,60,57,61,104,96,105,99,88,76,57,70,93,56,106,71,107,108,109,92,82,71,83,73,110,111,112,113,88,76,93,75,76,56,114,93,109,58,56,112,78,115,80,116,117,63,64,118,109,58,56,112,110,111,80,81,82,71,93,88,107,115,109,116,93,56,106,71,76,56,114,93,86,76,74,75,104,119,112,113,88,93,93,88,89,90,100,101,90,56,114,120,121,119,112,122,123,90,109,92,93,56,56,93,90,56,114,120,120,56,106,96,120,56,106,96,97,96,120,123,124,115,109,125,97,96,98,99,126,111,112,122,123,90,120,101,102,115,80,125,126,111,80,103,104,96,112,123,124,108,109,127,109,95,56,120,107,115,109,116,121,96,105,128,109,95,56,120,110,120,112,123,129,90,100,130,120,94,56,112,110,111,112,113,120,94,56,112,131,96,98,128,123,120,109,116,117,63,100,130,131,63,98,118,129,90,91,127,120,56,56,120,121,96,112,132,126,111,112,122,123,120,120,123,124,115,109,125,132,120,109,125,126,120,112,132,132,90,109,127,131,96,98,128,129,90,100,130,132,90,120,130,131,96,120,132,132,120,120,132]
private def trans : Array ℕ := #[0,1,1,0,2,4,3,2,6,5,3,2,7,9,8,7,10,9,4,10,13,12,5,11,6,3,3,6,7,12,8,14,8,15,15,8,12,9,15,12,7,9,13,10,14,12,12,11,8,12,15,12,13,12,13,7,14,8,8,14,15,15,15,15]
private def mask (i : ℕ) := masks[i]?.getD 0
private def cls (i : ℕ) := group[i]?.getD 15
private def target (i k : ℕ) := dest[4*i+k]?.getD 0
private def jump (g k : ℕ) := trans[4*g+k]?.getD 15
private def four {R : Type*} (f : ℕ→R) := [f 0,f 1,f 2,f 3]
private def agg : ℕ→ℕ→ℕ
  | 0, h => if h=15 then 0 else 1
  | n+1, h => (four fun k => agg n (jump h k)).sum
private def checks (i : ℕ) : Prop :=
  (mask i=0 ↔ cls i=15) ∧
  (∀ k : Fin 4, target i k < 133 ∧ mask (target i k) = follow (moves k) (mask i)) ∧
  (four fun k => cls (target i k)).Perm (four fun k => jump (cls i) k)
private instance (i : ℕ) : Decidable (checks i) := by unfold checks; infer_instance
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checked (i : ℕ) (h : i < 133) : checks i := by
  have E (q : Fin 12) : ∀ r : Fin 12, q.val*12+r.val < 133 → checks (q.val*12+r.val) := by
    fin_cases q <;> decide +kernel
  have e : i/12*12+i%12 = i := by omega
  simpa only [e] using E ⟨i/12,by omega⟩ ⟨i%12,by omega⟩ (by dsimp;omega)

private lemma aggregate (n i : ℕ) (hi : i < 133) :
    count n (mask i) = agg n (cls i) := by
  induction n generalizing i with
  | zero =>
    simp only [count,agg,(checked i hi).1]
  | succ n ih =>
    have h (k : ℕ) (hk : k < 4) : count n (follow (moves k) (mask i))=agg n (cls (target i k)) := by
      have E := (checked i hi).2.1 ⟨k,hk⟩
      change target i k < 133 ∧ mask (target i k)=_ at E
      rw [← E.2]; exact ih _ E.1
    have p := ((checked i hi).2.2.map (agg n)).sum_eq
    simp only [four,List.map_cons,List.map_nil,sum_cons,sum_nil,add_zero] at p
    rw [count,h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide)]
    simp only [agg,four,sum_cons,sum_nil,add_zero]
    simpa only [add_assoc] using p
private def P (h : ℕ) (n : ℚ) : ℚ :=
  match h with
    | 0 => 8*n^3-72*n^2+331*n-498
    | 1 => 24*n^2-120*n+267
    | 2 => 18*n^2-72*n+168
    | 3 => 24*n-18
    | 4 => 12*n^2-24*n+24
    | 5 => 6*n^2+6*n
    | 6 => 12*n^2-30*n+78
    | 7 => 18*n
    | 8 => 12
    | 9 => 12*n
    | 10 => 6*n^2+6*n
    | 11 => 24*n-12
    | 12 => 6*n+12
    | 13 => 6*n^2+24
    | 14 => 12*n+12
    | _ => 0
private def R (h : ℕ) (n : ℚ) : ℚ :=
  match h with
    | 0 => -48*n^2+72*n+480
    | 1 => 24*n^2-84*n-228
    | 2 => 6*n^2-30*n-156
    | 3 => 36
    | 4 => 12*n^2+24*n-12
    | 5 => 12*n+12
    | 6 => -72
    | 7 => 12
    | 8 => 0
    | 9 => 12
    | 10 => 12*n+12
    | 11 => 24
    | 12 => 0
    | 13 => -12
    | 14 => 0
    | _ => 0

private theorem jump_lt (h : ℕ) (hh : h < 16) (k : Fin 4) : jump h k < 16 := by
  have x : ∀ i : Fin 16, ∀ j : Fin 4, jump i j < 16 := by decide
  exact x ⟨h,hh⟩ k

private theorem cert_row (h : ℕ) (hh : h < 16) (n : ℚ) :
    2*P h (n+1) = P (jump h 0) n+P (jump h 1) n+P (jump h 2) n+P (jump h 3) n ∧
    R h (n+1) = R (jump h 0) n+R (jump h 1) n+R (jump h 2) n+R (jump h 3) n := by
  interval_cases h <;> constructor <;> norm_num [jump,trans,P,R] <;> ring

private theorem exact_agg (t h : ℕ) (hh : h < 16) :
    12*(agg (t+2) h : ℚ)=(2:ℚ)^(t+2)*P h (t+2)+R h (t+2) := by
  induction t generalizing h with
  | zero =>
    have ch : ∀j : Fin 16, 12*(agg 2 j : ℚ)=(2:ℚ)^2*P j 2+R j 2 := by decide +kernel
    simpa using ch ⟨h,hh⟩
  | succ t ih =>
    have eq (k : ℕ) (hk : k < 4) := ih (jump h k) (jump_lt h hh ⟨k,hk⟩)
    have H := cert_row h hh ((t:ℚ)+2)
    push_cast
    change 12*((agg (t+2) (jump h 0) + (agg (t+2) (jump h 1) +
      (agg (t+2) (jump h 2)+(agg (t+2) (jump h 3)+0))) : ℕ):ℚ) =
      (2:ℚ)^((t+2)+1)*P h ((t:ℚ)+1+2)+R h ((t:ℚ)+1+2)
    rw [show (t:ℚ)+1+2=t+2+1 by ring,pow_succ]
    push_cast
    linear_combination eq 0 (by decide) + eq 1 (by decide) + eq 2 (by decide) + eq 3 (by decide) - (2:ℚ)^(t+2)*H.1 - H.2

private def cubic (n : ℤ) : ℤ := 8*n^3-72*n^2+331*n-498
private def gap (n : ℚ) : ℚ := 40+6*n-4*n^2

private theorem exact_mean (n : ℕ) (hn : 2 ≤ n) :
    mean n = (cubic n : ℚ)/12+gap n/(2:ℚ)^n := by
  obtain ⟨t,rfl⟩ : ∃t, n=t+2 := ⟨n-2,by omega⟩
  have H := exact_agg t 0 (by decide)
  have b := aggregate (t+2) 0 (by decide)
  have m0 : mask 0=1 := by decide +kernel
  have c0 : cls 0=0 := by decide +kernel
  rw [m0,c0] at b
  unfold mean; rw [b]
  unfold cubic gap
  push_cast
  change 12*(agg (t+2) 0:ℚ) = (2:ℚ)^(t+2)*(8*((t:ℚ)+2)^3-72*(t+2)^2+331*(t+2)-498)+
    (-48*((t:ℚ)+2)^2+72*(t+2)+480) at H
  field_simp
  linear_combination H

private def adjust (n : ℕ) : ℤ :=
  if n%4=0 then -6 else if n%4=1 then 3 else if n%4=2 then 0 else -3

private def quasi : ℕ→ℤ
  | 0 => -42
  | 1 => -19
  | 2 => -5
  | 3 => 5
  | k+4 => quasi k+8*(k:ℤ)^2-16*k+57

private theorem quasi_exact : ∀n : ℕ, 12*quasi n=cubic n+adjust n
  | 0 | 1 | 2 | 3 => by decide
  | k+4 => by
    rw [quasi,show adjust (k+4)=adjust k by simp [adjust]]
    have h := quasi_exact k
    unfold cubic at *
    push_cast
    linear_combination h

private theorem small_gap (n : ℕ) (h : 11 ≤ n) :
    -(1/4:ℚ) < gap n/(2:ℚ)^n ∧ gap n/(2:ℚ)^n < 0 := by
  have V (k : ℕ) : 0 < 4*gap (k+11)+(2:ℚ)^(k+11) := by
    induction k with
    | zero => norm_num [gap]
    | succ k ih =>
      change 0 < 4*gap ((k+1:ℕ)+11)+(2:ℚ)^((k+11)+1)
      rw [pow_succ]
      push_cast
      unfold gap at *
      nlinarith [sq_nonneg (k:ℚ)]
  obtain ⟨k,rfl⟩ : ∃k, n=k+11 := ⟨n-11,by omega⟩
  constructor
  · rw [lt_div_iff₀ (by positivity)]; push_cast; linarith [V k]
  · apply div_neg_of_neg_of_pos _ (by positivity)
    unfold gap; push_cast; nlinarith [sq_nonneg (k:ℚ)]

private theorem rounded (n : ℕ) (h : 10≤n) : a n = quasi n := by
  rw [a,if_neg (by omega),round_eq_iff, exact_mean n (by omega)]
  change (quasi n : ℚ)-1/2 ≤ _ ∧ _ < (quasi n : ℚ)+1/2
  by_cases h10 : n=10
  · subst n; norm_num [cubic,gap,quasi]
  have G := small_gap n (by omega)
  have E : 12*(quasi n : ℚ)=(cubic n : ℚ)+(adjust n : ℚ) := by exact_mod_cast quasi_exact n
  have H : (-6:ℤ) ≤ adjust n ∧ adjust n ≤ 3 := by
    unfold adjust; split_ifs <;> decide
  have H1 : (-6:ℚ) ≤ (adjust n : ℚ) := by exact_mod_cast H.1
  have H2 : (adjust n : ℚ) ≤ 3 := by exact_mod_cast H.2
  constructor <;> linarith [G.1,G.2]

private theorem recurrence (n : ℕ) (hn : 17≤n) :
    a n=3*a (n-1)-3*a (n-2)+a (n-3)+a (n-4)-3*a (n-5)+3*a (n-6)-a (n-7) := by
  obtain ⟨t,rfl⟩ : ∃t, n=t+17 := ⟨n-17,by omega⟩
  have E (s : ℕ) : quasi (s+4) = quasi s + 8*(s:ℤ)^2-16*s+57 := rfl
  simp (disch := omega) only [Nat.reduceSubDiff,rounded]
  have H0 := E (t+13)
  have H1 := E (t+12)
  have H2 := E (t+11)
  have H3 := E (t+10)
  push_cast at H0 H1 H2 H3
  linear_combination H0-3*H1+3*H2-H3

set_option maxHeartbeats 1300000 in
lemma small : a 0=0 ∧ a 1=0 ∧ a 2=0 ∧ a 3=8 ∧ a 4=16 ∧ a 5=29 ∧ a 6=51 ∧ a 7=85 ∧ a 8=136 ∧ a 9=206 ∧ a 10=301 ∧ a 11=423 ∧ a 12=577 ∧ a 13=768 ∧ a 14=998 ∧ a 15=1272 ∧ a 16=1594 := by
  refine ⟨by norm_num [a],by norm_num [a],by norm_num [a],?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    rw [a,if_neg (by decide),exact_mean _ (by decide),round_eq_iff] <;> norm_num [cubic,gap]

set_option maxHeartbeats 2500000 in
private theorem generating : (1-X)^4*(1+X)*(1+X^2)*series = X^3*(8-8*X+5*X^2+4*X^3-5*X^4+
    13*X^5-3*X^6+2*X^7-X^8+3*X^10-4*X^11+3*X^12-X^13) := by
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16⟩ := small
  unfold series
  ring_nf
  ext (_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|k) <;>
    simp only [map_add,map_sub,map_neg,← map_ofNat C,coeff_C_mul,coeff_mul_C,
      coeff_X_pow_mul',coeff_mul_X_pow',coeff_succ_X_mul,coeff_succ_mul_X,coeff_X_pow,coeff_X,coeff_mk] <;>
    simp [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,Nat.add_assoc] <;> try norm_num
  have e := recurrence (k+17) (by omega)
  simp only [Nat.reduceSubDiff] at e
  linear_combination e

theorem result : Statement := ⟨recurrence,generating⟩

end BinaryBalls

theorem OMA.solution : type_of% @OMA.S_oeis_a332918.main := BinaryBalls.result
