import OMAReductions.R_oeis_a399572_R2_H2_R1_H2_R1
import Mathlib

-- Reduction oeis-a399572.R2.H2.R1.H2.R1.H2.R2 of step oeis-a399572.R2.H2.R1.H2.R1.H2
-- Credit: @jdehorty

namespace OMA.R_oeis_a399572_R2_H2_R1_H2_R1_H2_R2


open OMA.S_oeis_a399572 OMA.R_oeis_a399572_R2

/-!
Source: https://oeis.org/A399572
Credit: @jdehorty, Number Rosette framework https://doi.org/10.5281/zenodo.24490947
Statement by @keiichisince1986-bot. Uses @icypeppers' norm_one_orbit and
doubled from R2. Builds on the odd projection checks in #398342 and #398344.
Period lifting follows @PythonProgrammer77's A399572 notes #3271981 and
#3271997. The sieve here starts only at the three forbidden odd phases,
then checks that no lift survives. There is no upper bound on a.

The six residue triples modulo three encode j = 2,5,6,7,8,11 modulo 13.
The square test for 8 P(2j+1)+1 rules out j = 5,6,7 without a cutoff.
Split by the surviving index phases 5 and 17 versus 23 modulo 26.
The latter includes the bilateral offset -3.
-/

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
theorem phase : (∀ n k : ℕ, 2*padovan n=k*(k+1) →
    n%26 ∈ ([11,13,15] : List ℕ) → False) ∧
    (∀ j : ℕ, (padovan j%3,padovan (j+2)%3,padovan (j+1)%3) ∈
      ({(0,0,1),(1,1,1),(1,1,2),(1,2,1),(1,2,2),(2,0,2)} : Finset (ℕ × ℕ × ℕ)) →
      j%13=2 ∨ j%13=5 ∨ j%13=6 ∨ j%13=7 ∨ j%13=8 ∨ j%13=11) := by
  let triple (p n : ℕ) : ℕ × ℕ × ℕ := (padovan n % p, padovan (n+1) % p, padovan (n+2) % p)

  let twice (p : ℕ) (z : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
    let (a,c,b) := z
    ((a*a+2*b*c)%p,(b*b+2*a*c+c*c)%p,(2*a*b+2*b*c+c*c)%p)

  let step (p : ℕ) (z : ℕ × ℕ × ℕ) := (z.2.1,z.2.2,(z.1+z.2.1)%p)

  have step_ok (p n : ℕ) : step p (triple p n) = triple p (n+1) := by
    simp only [triple,step,Nat.add_assoc,Nat.reduceAdd,padovan]
    rw [Nat.add_comm (padovan (n+1)) (padovan n), ← Nat.add_mod]

  have twice_ok (p n : ℕ) : twice p (triple p n) = triple p (2*n) := by
    obtain ⟨h,i,j⟩ := doubled n
    simp only [triple, twice,h,i,j,pow_two]
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]

  let fast (p n : ℕ) : ℕ × ℕ × ℕ :=
    Nat.binaryRec (motive := fun _ => ℕ × ℕ × ℕ) (triple p 0)
      (fun bit _ prev => if bit then step p (twice p prev) else twice p prev) n

  have fast_ok (p n : ℕ) : fast p n = triple p n := by
    induction n using Nat.binaryRec with
    | zero => simp [fast]
    | bit b n ih =>
      unfold fast
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change twice p (triple p 0) = triple p 0
        exact twice_ok p 0))]
      change (if b then step p (twice p (fast p n)) else twice p (fast p n)) = _
      rw [ih,twice_ok,step_ok]
      cases b <;> simp [Nat.bit,two_mul]

  have periodic {p d : ℕ} (hi : fast p d = (1%p,0,0))
      (n : ℕ) : triple p n = triple p (n%d) := by
    rw [fast_ok p d] at hi
    have ret (i : ℕ) : triple p (d+i) = triple p i := by
      induction i with
      | zero => simpa [triple,padovan] using hi
      | succ i ih => rw [← Nat.add_assoc,← step_ok,ih,step_ok]
    have rep (j : ℕ) : triple p (d*j+n%d) = triple p (n%d) := by
      induction j with
      | zero => simp
      | succ j ih => rw [Nat.mul_succ,Nat.add_comm (d*j),Nat.add_assoc,ret,ih]
    simpa only [Nat.add_comm (d*(n/d)), Nat.mod_add_div] using rep (n/d)

  let pass (t : ℕ × ℕ) (r : ℕ) : Bool :=
    let p := t.1
    let v := (fast p (r % t.2)).1
    decide (((8*v+1)%p)^(p/2)%p ≤ 1)

  let valid (m : ℕ) (t : ℕ × ℕ) : Prop :=
    t.1.Prime ∧ 2 < t.1 ∧ 0 < t.2 ∧ t.2 < 65536 ∧ t.2 ∣ m ∧
    fast t.1 t.2 = (1%t.1,0,0)

  have pass_ok {m n k : ℕ} (tri : 2*padovan n=k*(k+1))
      {t : ℕ × ℕ} (h : valid m t) : pass t (n%m) = true := by
    rcases t with ⟨p,d⟩
    obtain ⟨hp,hp2,pos,hd,div,hi⟩ := h
    change p.Prime at hp
    change 2 < p at hp2
    change 0 < d at pos
    change d < 65536 at hd
    change d ∣ m at div
    have cyc := periodic (p:=p) (d:=d) hi n
    simp only [pass,decide_eq_true_eq,Nat.mod_mod_of_dvd n div,
      fast_ok p (n%d),← cyc]
    have sq : 8*padovan n+1=(2*k+1)^2 := by nlinarith
    have rem : (8*(padovan n%p)+1)%p=((2*k+1)^2)%p := by
      rw [← sq]; simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_mod]
    change ((8*(padovan n%p)+1)%p)^(p/2)%p ≤ 1
    rw [rem,← Nat.pow_mod,← pow_mul]
    obtain ⟨j,hj⟩ := hp.odd_of_ne_two (by omega)
    rw [show 2*(p/2)=p-1 by omega]
    by_cases hz : p ∣ 2*k+1
    · rw [Nat.mod_eq_zero_of_dvd (dvd_pow hz (by omega : p-1 ≠ 0))]; omega
    · have fe := Nat.ModEq.pow_card_sub_one_eq_one hp ((hp.coprime_iff_not_dvd.mpr hz).symm)
      rw [Nat.mod_eq_of_modEq fe (by omega)]

  let check (m f : ℕ) (src dst : List ℕ) (tests : List (ℕ × ℕ)) : Bool :=
    src.all fun a => (List.range f).all fun j =>
      let r := a+m*j
      !(tests.all fun t => pass t r) || dst.contains r

  have liftStep {m f n k : ℕ} {src dst : List ℕ} {tests : List (ℕ × ℕ)}
      (tri : 2*padovan n=k*(k+1)) (hf : 0 < f)
      (valids : ∀ t ∈ tests, valid (m*f) t)
      (cert : check m f src dst tests = true) (h : n%m ∈ src) : n%(m*f) ∈ dst := by
    have c := List.all_eq_true.mp (List.all_eq_true.mp cert _ h) (n/m%f)
      (List.mem_range.mpr (Nat.mod_lt _ hf))
    have id : n%m+m*(n/m%f) = n%(m*f) := by
      simpa only [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] using Nat.mod_add_div (n%(m*f)) m
    have yes : tests.all (fun t => pass t (n%(m*f))) = true :=
      List.all_eq_true.mpr fun t ht => pass_ok tri (valids t ht)
    simpa [id,yes] using c
  let LA0 : List ℕ := [11, 13, 15]
  let TA0 : List (ℕ × ℕ) := [(5, 24)]
  have VA0 : ∀ t ∈ TA0, valid (26*12) t := by
    simp only [TA0,List.mem_cons,List.not_mem_nil,or_false]
    intro t ht
    rcases ht with rfl
    · exact ⟨by norm_num, by decide, by decide, by decide, by decide, by decide +kernel⟩
  have CA0 : check 26 12 LA0 [41, 65, 89, 93, 117, 141, 145, 169, 171, 193, 195, 197, 219, 221, 223, 245, 247, 271] TA0 = true := by decide +kernel

  let LA1 : List ℕ := [41, 65, 89, 93, 117, 141, 145, 169, 171, 193, 195, 197, 219, 221, 223, 245, 247, 271]
  let TA1 : List (ℕ × ℕ) := [(11, 120)]
  have VA1 : ∀ t ∈ TA1, valid (312*5) t := by
    simp only [TA1,List.mem_cons,List.not_mem_nil,or_false]
    intro t ht
    rcases ht with rfl
    · exact ⟨by norm_num, by decide, by decide, by decide, by decide, by decide +kernel⟩
  have CA1 : check 312 5 LA1 [41, 65, 89, 93, 117, 141, 169, 171, 195, 219, 245, 247, 271, 353, 377, 401, 429, 453, 457, 481, 483, 507, 509, 531, 535, 665, 689, 713, 717, 741, 769, 795, 817, 819, 843, 845, 847, 869, 871, 895, 977, 1001, 1025, 1029, 1053, 1077, 1081, 1107, 1129, 1131, 1155, 1207, 1289, 1313, 1337, 1341, 1389, 1417, 1419, 1441, 1443, 1445, 1467, 1469, 1471, 1495] TA1 = true := by decide +kernel

  let LA2 : List ℕ := [41, 65, 89, 93, 117, 141, 169, 171, 195, 219, 245, 247, 271, 353, 377, 401, 429, 453, 457, 481, 483, 507, 509, 531, 535, 665, 689, 713, 717, 741, 769, 795, 817, 819, 843, 845, 847, 869, 871, 895, 977, 1001, 1025, 1029, 1053, 1077, 1081, 1107, 1129, 1131, 1155, 1207, 1289, 1313, 1337, 1341, 1389, 1417, 1419, 1441, 1443, 1445, 1467, 1469, 1471, 1495]
  let TA2 : List (ℕ × ℕ) := [(19, 180)]
  have VA2 : ∀ t ∈ TA2, valid (1560*3) t := by
    simp only [TA2,List.mem_cons,List.not_mem_nil,or_false]
    intro t ht
    rcases ht with rfl
    · exact ⟨by norm_num, by decide, by decide, by decide, by decide, by decide +kernel⟩
  have CA2 : check 1560 3 LA2 [41, 117, 353, 377, 401, 429, 481, 483, 507, 535, 665, 713, 717, 819, 843, 845, 847, 895, 977, 1025, 1053, 1077, 1081, 1107, 1207, 1337, 1417, 1419, 1441, 1443, 1445, 1467, 1471, 1495, 1625, 1677, 1729, 1731, 1779, 1805, 1807, 1831, 1913, 1989, 2017, 2041, 2091, 2273, 2277, 2377, 2537, 2561, 2589, 2637, 2641, 2667, 2873, 2897, 2949, 2979, 3001, 3003, 3005, 3027, 3055, 3185, 3213, 3237, 3339, 3365, 3367, 3497, 3573, 3577, 3601, 3603, 3627, 3655, 3785, 3837, 3889, 3937, 3939, 3963, 3965, 3967, 3991, 4015, 4145, 4149, 4197, 4201, 4249, 4251, 4327, 4433, 4509, 4537, 4561] TA2 = true := by decide +kernel

  let LA3 : List ℕ := [41, 117, 353, 377, 401, 429, 481, 483, 507, 535, 665, 713, 717, 819, 843, 845, 847, 895, 977, 1025, 1053, 1077, 1081, 1107, 1207, 1337, 1417, 1419, 1441, 1443, 1445, 1467, 1471, 1495, 1625, 1677, 1729, 1731, 1779, 1805, 1807, 1831, 1913, 1989, 2017, 2041, 2091, 2273, 2277, 2377, 2537, 2561, 2589, 2637, 2641, 2667, 2873, 2897, 2949, 2979, 3001, 3003, 3005, 3027, 3055, 3185, 3213, 3237, 3339, 3365, 3367, 3497, 3573, 3577, 3601, 3603, 3627, 3655, 3785, 3837, 3889, 3937, 3939, 3963, 3965, 3967, 3991, 4015, 4145, 4149, 4197, 4201, 4249, 4251, 4327, 4433, 4509, 4537, 4561]
  let TA3 : List (ℕ × ℕ) := [(7, 48), (79, 3120)]
  have VA3 : ∀ t ∈ TA3, valid (4680*2) t := by
    simp only [TA3,List.mem_cons,List.not_mem_nil,or_false]
    intro t ht
    rcases ht with rfl | rfl
    · exact ⟨by norm_num, by decide, by decide, by decide, by decide, by decide +kernel⟩
    · exact ⟨by norm_num, by decide, by decide, by decide, by decide, by decide +kernel⟩
  have CA3 : check 4680 2 LA3 [353, 377, 401, 481, 507, 665, 843, 845, 847, 895, 977, 1025, 1053, 1107, 1207, 1419, 1467, 1677, 1729, 1779, 1831, 2017, 2091, 2537, 2637, 2979, 3003, 3005, 3055, 3185, 3213, 3365, 3497, 3601, 3627, 3785, 3937, 3963, 3965, 3967, 4015, 4145, 4251, 4327, 4433, 4509, 4721, 4797, 5187, 5215, 5345, 5499, 5525, 5527, 5657, 5705, 5757, 6099, 6123, 6125, 6151, 6175, 6305, 6485, 6511, 6593, 6721, 7057, 7217, 7347, 7553, 7629, 7659, 7707, 7917, 8019, 8253, 8257, 8307, 8335, 8465, 8619, 8645, 8647, 8671, 8825, 8877] TA3 = true := by decide +kernel

  let LA4 : List ℕ := [353, 377, 401, 481, 507, 665, 843, 845, 847, 895, 977, 1025, 1053, 1107, 1207, 1419, 1467, 1677, 1729, 1779, 1831, 2017, 2091, 2537, 2637, 2979, 3003, 3005, 3055, 3185, 3213, 3365, 3497, 3601, 3627, 3785, 3937, 3963, 3965, 3967, 4015, 4145, 4251, 4327, 4433, 4509, 4721, 4797, 5187, 5215, 5345, 5499, 5525, 5527, 5657, 5705, 5757, 6099, 6123, 6125, 6151, 6175, 6305, 6485, 6511, 6593, 6721, 7057, 7217, 7347, 7553, 7629, 7659, 7707, 7917, 8019, 8253, 8257, 8307, 8335, 8465, 8619, 8645, 8647, 8671, 8825, 8877]
  let TA4 : List (ℕ × ℕ) := [(271, 270), (53, 1404)]
  have VA4 : ∀ t ∈ TA4, valid (9360*3) t := by
    simp only [TA4,List.mem_cons,List.not_mem_nil,or_false]
    intro t ht
    rcases ht with rfl | rfl
    · exact ⟨by norm_num, by decide, by decide, by decide, by decide, by decide +kernel⟩
    · exact ⟨by norm_num, by decide, by decide, by decide, by decide, by decide +kernel⟩
  have CA4 : check 9360 3 LA4 [847, 895, 1107, 3003, 3213, 3785, 3965, 4327, 5187, 5215, 5345, 6125, 6175, 6511, 6721, 7057, 7553, 8335, 8619, 8645, 9713, 10567, 10779, 11451, 12365, 12415, 12987, 13145, 13611, 13793, 14887, 15665, 15953, 16417, 16989, 17067, 17825, 18005, 18237, 19097, 19201, 19227, 19385, 19927, 20397, 20551, 20737, 20811, 21723, 22683, 22685, 23047, 24819, 24843, 24845, 24871, 25025, 26067, 27027, 27185] TA4 = true := by decide +kernel

  let LA5 : List ℕ := [847, 895, 1107, 3003, 3213, 3785, 3965, 4327, 5187, 5215, 5345, 6125, 6175, 6511, 6721, 7057, 7553, 8335, 8619, 8645, 9713, 10567, 10779, 11451, 12365, 12415, 12987, 13145, 13611, 13793, 14887, 15665, 15953, 16417, 16989, 17067, 17825, 18005, 18237, 19097, 19201, 19227, 19385, 19927, 20397, 20551, 20737, 20811, 21723, 22683, 22685, 23047, 24819, 24843, 24845, 24871, 25025, 26067, 27027, 27185]
  let TA5 : List (ℕ × ℕ) := [(101, 100), (5851, 5850), (17551, 5850)]
  have VA5 : ∀ t ∈ TA5, valid (28080*5) t := by
    simp only [TA5,List.mem_cons,List.not_mem_nil,or_false]
    intro t ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by decide, by decide, by decide, by decide, by decide +kernel⟩
    · exact ⟨by norm_num, by decide, by decide, by decide, by decide, by decide +kernel⟩
    · exact ⟨by norm_num, by decide, by decide, by decide, by decide, by decide +kernel⟩
  have CA5 : check 28080 5 LA5 [5215, 13793, 16417, 19097, 22683, 34591, 34801, 39531, 41691, 41873, 47177, 48631, 57007, 59163, 63217, 74397, 76897, 81003, 103441, 104791, 105963, 117535, 118831, 119041, 120939, 124735, 125931, 127207, 129387, 133057, 133131, 135003] TA5 = true := by decide +kernel

  let LA6 : List ℕ := [5215, 13793, 16417, 19097, 22683, 34591, 34801, 39531, 41691, 41873, 47177, 48631, 57007, 59163, 63217, 74397, 76897, 81003, 103441, 104791, 105963, 117535, 118831, 119041, 120939, 124735, 125931, 127207, 129387, 133057, 133131, 135003]
  let TA6 : List (ℕ × ℕ) := [(991, 990), (109, 1485), (3433, 3432), (89, 3960), (23761, 23760), (25741, 25740), (199, 39600), (42901, 42900)]
  have VA6 : ∀ t ∈ TA6, valid (140400*11) t := by
    simp only [TA6,List.mem_cons,List.not_mem_nil,or_false]
    intro t ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by decide, by decide, by decide, by decide, by decide +kernel⟩
    · exact ⟨by norm_num, by decide, by decide, by decide, by decide, by decide +kernel⟩
    · exact ⟨by norm_num, by decide, by decide, by decide, by decide, by decide +kernel⟩
    · exact ⟨by norm_num, by decide, by decide, by decide, by decide, by decide +kernel⟩
    · exact ⟨by norm_num, by decide, by decide, by decide, by decide, by decide +kernel⟩
    · exact ⟨by norm_num, by decide, by decide, by decide, by decide, by decide +kernel⟩
    · exact ⟨by norm_num, by decide, by decide, by decide, by decide, by decide +kernel⟩
    · exact ⟨by norm_num, by decide, by decide, by decide, by decide, by decide +kernel⟩
  have CA6 : check 140400 11 LA6 [736591, 1305473] TA6 = true := by decide +kernel

  let LA7 : List ℕ := [736591, 1305473]
  let TA7 : List (ℕ × ℕ) := [(307, 306), (1871, 1870), (103, 3536), (3673, 3672), (67, 4488), (6121, 6120), (33151, 11050)]
  have VA7 : ∀ t ∈ TA7, valid (1544400*17) t := by
    simp only [TA7,List.mem_cons,List.not_mem_nil,or_false]
    intro t ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by decide, by decide, by decide, by decide, by decide +kernel⟩
    · exact ⟨by norm_num, by decide, by decide, by decide, by decide, by decide +kernel⟩
    · exact ⟨by norm_num, by decide, by decide, by decide, by decide, by decide +kernel⟩
    · exact ⟨by norm_num, by decide, by decide, by decide, by decide, by decide +kernel⟩
    · exact ⟨by norm_num, by decide, by decide, by decide, by decide, by decide +kernel⟩
    · exact ⟨by norm_num, by decide, by decide, by decide, by decide, by decide +kernel⟩
    · exact ⟨by norm_num, by decide, by decide, by decide, by decide, by decide +kernel⟩
  have CA7 : check 1544400 17 LA7 [] TA7 = true := by decide +kernel

  have killA {n k : ℕ} (tri : 2*padovan n=k*(k+1)) (h : n%26 ∈ ([11, 13, 15] : List ℕ)) : False := by
    have h0 : n%312 ∈ [41, 65, 89, 93, 117, 141, 145, 169, 171, 193, 195, 197, 219, 221, 223, 245, 247, 271] := liftStep tri (by decide : 0 < 12) VA0 CA0 h
    have h1 : n%1560 ∈ [41, 65, 89, 93, 117, 141, 169, 171, 195, 219, 245, 247, 271, 353, 377, 401, 429, 453, 457, 481, 483, 507, 509, 531, 535, 665, 689, 713, 717, 741, 769, 795, 817, 819, 843, 845, 847, 869, 871, 895, 977, 1001, 1025, 1029, 1053, 1077, 1081, 1107, 1129, 1131, 1155, 1207, 1289, 1313, 1337, 1341, 1389, 1417, 1419, 1441, 1443, 1445, 1467, 1469, 1471, 1495] := liftStep tri (by decide : 0 < 5) VA1 CA1 h0
    have h2 : n%4680 ∈ [41, 117, 353, 377, 401, 429, 481, 483, 507, 535, 665, 713, 717, 819, 843, 845, 847, 895, 977, 1025, 1053, 1077, 1081, 1107, 1207, 1337, 1417, 1419, 1441, 1443, 1445, 1467, 1471, 1495, 1625, 1677, 1729, 1731, 1779, 1805, 1807, 1831, 1913, 1989, 2017, 2041, 2091, 2273, 2277, 2377, 2537, 2561, 2589, 2637, 2641, 2667, 2873, 2897, 2949, 2979, 3001, 3003, 3005, 3027, 3055, 3185, 3213, 3237, 3339, 3365, 3367, 3497, 3573, 3577, 3601, 3603, 3627, 3655, 3785, 3837, 3889, 3937, 3939, 3963, 3965, 3967, 3991, 4015, 4145, 4149, 4197, 4201, 4249, 4251, 4327, 4433, 4509, 4537, 4561] := liftStep tri (by decide : 0 < 3) VA2 CA2 h1
    have h3 : n%9360 ∈ [353, 377, 401, 481, 507, 665, 843, 845, 847, 895, 977, 1025, 1053, 1107, 1207, 1419, 1467, 1677, 1729, 1779, 1831, 2017, 2091, 2537, 2637, 2979, 3003, 3005, 3055, 3185, 3213, 3365, 3497, 3601, 3627, 3785, 3937, 3963, 3965, 3967, 4015, 4145, 4251, 4327, 4433, 4509, 4721, 4797, 5187, 5215, 5345, 5499, 5525, 5527, 5657, 5705, 5757, 6099, 6123, 6125, 6151, 6175, 6305, 6485, 6511, 6593, 6721, 7057, 7217, 7347, 7553, 7629, 7659, 7707, 7917, 8019, 8253, 8257, 8307, 8335, 8465, 8619, 8645, 8647, 8671, 8825, 8877] := liftStep tri (by decide : 0 < 2) VA3 CA3 h2
    have h4 : n%28080 ∈ [847, 895, 1107, 3003, 3213, 3785, 3965, 4327, 5187, 5215, 5345, 6125, 6175, 6511, 6721, 7057, 7553, 8335, 8619, 8645, 9713, 10567, 10779, 11451, 12365, 12415, 12987, 13145, 13611, 13793, 14887, 15665, 15953, 16417, 16989, 17067, 17825, 18005, 18237, 19097, 19201, 19227, 19385, 19927, 20397, 20551, 20737, 20811, 21723, 22683, 22685, 23047, 24819, 24843, 24845, 24871, 25025, 26067, 27027, 27185] := liftStep tri (by decide : 0 < 3) VA4 CA4 h3
    have h5 : n%140400 ∈ [5215, 13793, 16417, 19097, 22683, 34591, 34801, 39531, 41691, 41873, 47177, 48631, 57007, 59163, 63217, 74397, 76897, 81003, 103441, 104791, 105963, 117535, 118831, 119041, 120939, 124735, 125931, 127207, 129387, 133057, 133131, 135003] := liftStep tri (by decide : 0 < 5) VA5 CA5 h4
    have h6 : n%1544400 ∈ [736591, 1305473] := liftStep tri (by decide : 0 < 11) VA6 CA6 h5
    have h7 : n%26254800 ∈ [] := liftStep tri (by decide : 0 < 17) VA7 CA7 h6
    simp at h7

  let groupB : Finset (ℕ × ℕ × ℕ) :=
    {(0,0,1), (1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,2)}

  have decode (j : ℕ) (h : (padovan j % 3, padovan (j+2)%3, padovan (j+1)%3) ∈ groupB) :
      j%13 = 2 ∨ j%13 = 5 ∨ j%13 = 6 ∨ j%13 = 7 ∨ j%13 = 8 ∨ j%13 = 11 := by
    let swap := fun z : ℕ × ℕ × ℕ => (z.1,z.2.2,z.2.1)
    change swap (triple 3 j) ∈ groupB at h
    rw [periodic (p:=3) (d:=13) (by decide +kernel) j] at h
    have tab : ∀ u : Fin 13, swap (triple 3 u.val) ∈ groupB →
        u.val = 2 ∨ u.val = 5 ∨ u.val = 6 ∨ u.val = 7 ∨ u.val = 8 ∨ u.val = 11 := by
      simp only [swap, triple, groupB]
      decide +kernel
    exact tab ⟨j%13,Nat.mod_lt _ (by decide)⟩ h


  exact ⟨fun _ _ ht hh => killA ht hh, decode⟩

def H1 : Prop :=
  ∀ n k : ℕ, 55 ≤ n → (n % 26 = 5 ∨ n % 26 = 17) →
    2 * padovan n ≠ k*(k+1)

def H2 : Prop :=
  ∀ n k : ℕ, 55 ≤ n → n % 26 = 23 → 2 * padovan n ≠ k*(k+1)

theorem main : H1 → H2 → OMA.R_oeis_a399572_R2_H2_R1_H2_R1.H2 := by
  intro one two a b c k ha _ _ _ _ _ _ hg hn ht
  obtain ⟨j,rfl,rfl,rfl⟩ := norm_one_orbit _ _ _ hn
  rw [← (doubled j).2.1] at ht
  have small : ∀ t : Fin 27, padovan t.val ≤ 300 := by decide +kernel
  have lo : 27 ≤ j := by
    by_contra! h
    exact (not_lt.mpr (small ⟨j,h⟩)) ha
  have rem := phase.2 j hg
  have idx : (2*j+1)%26=2*(j%13)+1 := by omega
  exfalso
  rcases rem with v|v|v|v|v|v
  · exact one _ _ (by omega) (Or.inl (by omega)) ht
  · exact phase.1 _ _ ht (by rw [idx,v]; decide)
  · exact phase.1 _ _ ht (by rw [idx,v]; decide)
  · exact phase.1 _ _ ht (by rw [idx,v]; decide)
  · exact one _ _ (by omega) (Or.inr (by omega)) ht
  · exact two _ _ (by omega) (by omega) ht

end OMA.R_oeis_a399572_R2_H2_R1_H2_R1_H2_R2
