import OMAReductions.R_oeis_a174161_R1_H2_R1_H2_R1

-- Step oeis-a174161.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a174161.R1.H2.R1.H2.R1
-- Credit: @damred

open OMA.S_oeis_a174161

-- A structurally recursive prefix of the usual least-factor computation.
private def trial (n : ℕ) : ℕ → ℕ → ℕ
  | 0, d => Nat.minFacAux n d
  | t+1, d => if n < d*d then n else if d ∣ n then d else trial n t (d+2)

private theorem trial_eq (n t d : ℕ) : trial n t d = Nat.minFacAux n d := by
  induction t generalizing d with
  | zero => rfl
  | succ t ih =>
    rw [trial, Nat.minFacAux, ih]

private def least (n : ℕ) := if 2 ∣ n then 2 else trial n 2000 3

private theorem least_eq (n : ℕ) : least n = n.minFac := by
  rw [least, Nat.minFac, trial_eq]

private def fresh (l : List ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | t+1, x =>
    if x == 1 then 0 else
    let d := least x
    if l.contains d then fresh l t (x / d) else d

private def eligible (l : List ℕ) (x p : ℕ) : Prop := p.Prime ∧ p ∣ x ∧ p ∉ l

private theorem fresh_spec (l : List ℕ) (t x p : ℕ) (h : fresh l t x = p) (hp : p ≠ 1) :
    (p ≠ 0 → eligible l x p) ∧ (∀ q, eligible l x q → p ≠ 0 ∧ p ≤ q) := by
  induction t generalizing x with
  | zero => exact (hp h.symm).elim
  | succ t ih =>
    rw [fresh] at h
    split at h
    · rename_i hx
      have ex : x = 1 := by simpa using hx
      refine ⟨fun hn => (hn h.symm).elim, ?_⟩
      rintro q ⟨hq, hd, _⟩
      rw [ex] at hd
      exact (hq.ne_one (Nat.eq_one_of_dvd_one hd)).elim
    · rename_i hx
      have hx' : x ≠ 1 := by simpa using hx
      simp only [least_eq] at h
      split at h
      · rename_i hm
        have hm' := List.contains_iff_mem.mp hm
        have he := Nat.mul_div_cancel' (Nat.minFac_dvd x)
        obtain ⟨h₁,h₂⟩ := ih _ h
        constructor
        · intro hn
          obtain ⟨ha,hb,hc⟩ := h₁ hn
          exact ⟨ha, dvd_trans hb (show x / x.minFac ∣ x from ⟨x.minFac, by rw [Nat.mul_comm, he]⟩), hc⟩
        · rintro q ⟨hq,hd,hq'⟩
          apply h₂ q
          have hd' : q ∣ x.minFac * (x / x.minFac) := by rwa [he]
          rcases hq.dvd_mul.mp hd' with hqf | hqr
          · have eq := (Nat.prime_dvd_prime_iff_eq hq (Nat.minFac_prime hx')).mp hqf
            exact (hq' (eq.symm ▸ hm')).elim
          · exact ⟨hq,hqr,hq'⟩
      · rename_i hm
        subst p
        exact ⟨fun _ => ⟨Nat.minFac_prime hx', Nat.minFac_dvd x,
          fun ha => hm (List.contains_iff_mem.mpr ha)⟩,
          fun _ hq => ⟨(Nat.minFac_prime hx').ne_zero, Nat.minFac_le_of_dvd hq.1.two_le hq.2.1⟩⟩

private def test (l : List ℕ) (j : ℕ) := fresh l 24 (2 * j * l.headD 0 - 1)

private def earlier (l : List ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => (test l (i+1) == 0) && earlier l i

private theorem skipped (l : List ℕ) (i : ℕ) (h : earlier l i = true)
    (j : ℕ) (hj : 1 ≤ j) (hji : j ≤ i) (q : ℕ)
    (hq : eligible l (2*j*l.headD 0-1) q) : False := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [earlier, Bool.and_eq_true, beq_iff_eq] at h
    rcases Nat.eq_or_lt_of_le hji with eq | lt
    · subst j
      exact ((fresh_spec l 24 _ 0 h.1 (by decide)).2 q hq).1 rfl
    · exact ih h.2 (by omega)

private def good (l : List ℕ) (j p : ℕ) : Bool :=
  (1 ≤ j) && (2 ≤ p) && (test l j == p) && earlier l (j-1)

private theorem step_ok (l : List ℕ) (j p : ℕ) (h : good l j p = true) :
    kmin l = j ∧ next l = p := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hj,hp⟩,ht⟩,he⟩ := h
  have hs := fresh_spec l 24 _ p ht (by omega)
  have heP := hs.1 (by omega)
  have step : kmin l = j := by
    let S := {i : ℕ | 1 ≤ i ∧ ∃ q, eligible l (2*i*l.headD 0-1) q}
    have hjS : j ∈ S := ⟨hj, p, heP⟩
    change sInf S = j
    apply le_antisymm (Nat.sInf_le hjS)
    obtain ⟨hi,q,hq⟩ := Nat.sInf_mem (show S.Nonempty from ⟨j,hjS⟩)
    by_contra hl
    exact skipped l _ he _ hi (by omega) q hq
  refine ⟨step, ?_⟩
  unfold next
  rw [step]
  let T := {q | eligible l (2*j*l.headD 0-1) q}
  change sInf T = p
  exact le_antisymm (Nat.sInf_le (show p ∈ T from heP))
    (hs.2 _ (Nat.sInf_mem (show T.Nonempty from ⟨p,heP⟩))).2

private def verify : List (ℕ × ℕ) → List ℕ → Bool
  | [], _ => true
  | (j,p)::xs, l => good l j p && verify xs (p::l)

private def advance (l : List ℕ) (a : ℕ × ℕ) := a.2 :: l

private theorem combine (x y : List (ℕ × ℕ)) (l : List ℕ)
    (hx : verify x l = true) (hy : verify y (x.foldl advance l) = true) :
    verify (x ++ y) l = true := by
  induction x generalizing l with
  | nil => exact hy
  | cons a xs ih =>
    obtain ⟨j,p⟩ := a
    rw [verify, Bool.and_eq_true] at hx
    rw [List.cons_append, verify, Bool.and_eq_true]
    exact ⟨hx.1, ih _ hx.2 hy⟩

private def block0 : List (ℕ × ℕ) := [
  (1,3), (1,5), (2,19), (1,37), (1,73), (1,29),
  (2,23), (2,7), (1,13), (2,17), (1,11), (2,43),
  (3,257), (2,79), (1,157), (1,313), (2,139), (1,277),
  (2,41), (2,163), (2,31), (1,61), (4,487), (2,59),
  (2,47), (3,281), (2,1123), (1,449), (2,359), (1,239),
  (1,53), (2,211), (1,421), (3,101), (1,67), (2,89),
  (2,71), (2,283), (1,113), (3,677), (2,2707), (1,5413),
  (1,433), (1,173), (2,691), (1,1381), (1,251), (1,167),
  (5,1669), (5,5563), (2,7417), (3,44501), (2,431), (2,1723),
  (2,2297), (1,1531), (1,3061), (1,6121), (1,12241), (1,24481)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check0 : verify block0 [2] = true := by decide +kernel

private def prefix1 := block0.foldl advance [2]

private def block1 : List (ℕ × ℕ) := [
  (1,4451), (2,937), (1,1873), (1,107), (3,641), (2,233),
  (3,127), (3,761), (2,179), (5,1789), (3,10733), (2,6133),
  (1,223), (3,191), (2,109), (3,653), (2,373), (1,149),
  (4,397), (3,2381), (3,2857), (1,197), (1,131), (2,523),
  (3,3137), (2,12547), (1,1091), (1,727), (1,1453), (1,83),
  (2,331), (1,661), (1,1321), (2,587), (2,2347), (3,14081),
  (2,151), (3,181), (2,241), (7,3373), (2,1499), (4,571),
  (3,137), (2,547), (1,1093), (4,1249), (1,227), (2,907),
  (3,5441), (2,3109), (1,6217), (1,12433), (1,4973), (2,19891),
  (1,5683), (1,2273), (2,9091), (1,18181), (1,2797), (3,97)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check1 : verify block1 prefix1 = true := by decide +kernel

private def prefix2 := block1.foldl advance prefix1

private def block2 : List (ℕ × ℕ) := [
  (1,193), (4,1543), (1,617), (2,2467), (1,4933), (1,1973),
  (1,263), (2,1051), (2,467), (1,311), (4,829), (1,1657),
  (1,3313), (2,631), (3,757), (2,1009), (1,2017), (2,2689),
  (4,439), (1,877), (1,1753), (1,701), (2,2803), (4,1319),
  (1,293), (2,1171), (1,2341), (2,3121), (4,24967), (2,33289),
  (1,9511), (1,827), (2,3307), (1,389), (3,2333), (3,13997),
  (2,55987), (1,111973), (1,44789), (1,269), (3,1613), (2,6451),
  (3,7741), (2,10321), (1,20641), (1,41281), (1,82561), (1,883),
  (1,353), (4,941), (3,1129), (3,521), (1,347), (3,2081),
  (5,20809), (1,41617), (1,83233), (2,110977), (1,221953), (1,1153)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check2 : verify block2 prefix2 = true := by decide +kernel

private def prefix3 := block2.foldl advance prefix2

private def block3 : List (ℕ × ℕ) := [
  (1,461), (1,307), (1,613), (3,3677), (3,1697), (3,10181),
  (3,643), (2,857), (4,457), (3,2741), (2,577), (2,769),
  (3,659), (5,599), (2,479), (2,383), (4,1021), (2,1361),
  (2,5443), (4,43543), (1,17417), (1,683), (2,2731), (5,9103),
  (2,229), (3,1373), (3,8237), (6,1019), (3,6113), (2,499),
  (1,997), (1,1993), (1,797), (2,3187), (1,6373), (1,2549),
  (1,1699), (3,10193), (2,40771), (1,1117), (2,1489), (3,8933),
  (2,35731), (3,809), (2,647), (2,199), (3,1193), (2,367),
  (1,733), (2,977), (2,3907), (1,601), (1,1201), (2,1601),
  (2,337), (1,673), (5,2243), (2,8971), (2,443), (3,2657)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check3 : verify block3 prefix3 = true := by decide +kernel

private def prefix4 := block3.foldl advance prefix3

private def block4 : List (ℕ × ℕ) := [
  (2,10627), (1,401), (4,1069), (1,2137), (1,4273), (1,1709),
  (2,1367), (1,911), (1,607), (1,1213), (7,16981), (1,33961),
  (2,45281), (1,30187), (1,60373), (3,362237), (2,1448947), (1,2897893),
  (1,8461), (1,16921), (1,787), (2,1049), (2,839), (3,719),
  (6,8627), (3,271), (1,541), (2,103), (4,823), (2,1097),
  (3,6581), (2,2393), (2,563), (2,2251), (2,3001), (2,4001),
  (2,1231), (6,14771), (2,59083), (1,23633), (2,94531), (1,189061),
  (1,3469), (1,991), (4,7927), (5,26423), (2,105691), (2,557),
  (5,5569), (3,33413), (4,89101), (2,118801), (3,3853), (3,23117),
  (2,92467), (2,123289), (1,246577), (1,29009), (3,15823), (1,6329)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check4 : verify block4 prefix4 = true := by decide +kernel

private def prefix5 := block4.foldl advance prefix4

private def block5 : List (ℕ × ℕ) := [
  (1,4219), (4,33751), (1,9643), (4,7013), (2,28051), (1,56101),
  (3,2927), (1,1951), (4,15607), (3,3229), (3,19373), (2,77491),
  (1,154981), (1,18233), (2,72931), (1,145861), (1,291721), (1,25367),
  (1,1879), (3,11273), (4,1307), (2,5227), (1,10453), (3,1063),
  (4,773), (3,4637), (4,2473), (5,8243), (2,32971), (2,43961),
  (1,9769), (1,2791), (1,5581), (1,11161), (4,8117), (2,32467),
  (1,5903), (5,59029), (1,118057), (3,4691), (4,1787), (4,953),
  (3,5717), (2,1759), (1,3517), (3,21101), (2,7673), (3,2423),
  (2,881), (7,4111), (1,8221), (4,5059), (4,40471), (2,17987),
  (2,71947), (1,3889), (3,23333), (4,1447), (3,8681), (2,2671)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check5 : verify block5 prefix5 = true := by decide +kernel

private def prefix6 := block5.foldl advance prefix5

private def block6 : List (ℕ × ℕ) := [
  (2,1187), (3,7121), (5,71209), (4,569671), (2,23017), (1,3541),
  (2,4721), (2,821), (5,8209), (1,16417), (1,32833), (2,43777),
  (1,87553), (1,5003), (2,20011), (1,1291), (2,1721), (2,6883),
  (1,2753), (4,2447), (2,9787), (2,13049), (1,8699), (1,1933),
  (2,859), (3,5153), (2,20611), (1,41221), (1,4339), (1,8677),
  (2,503), (2,2011), (1,4021), (4,1693), (3,1451), (1,967),
  (2,1289), (2,1031), (3,1237), (4,1979), (2,1583), (3,9497),
  (2,37987), (2,16883), (2,67531), (6,26141), (4,69709), (4,557671),
  (2,8171), (1,419), (8,6703), (4,53623), (3,24749), (1,2357),
  (1,1571), (1,349), (5,1163), (2,4651), (4,1283), (5,12829)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check6 : verify block6 prefix6 = true := by decide +kernel

private def prefix7 := block6.foldl advance prefix6

private def block7 : List (ℕ × ℕ) := [
  (1,25657), (3,153941), (5,14387), (6,172643), (2,2099), (1,1399),
  (5,4663), (8,1913), (4,5101), (2,2267), (1,1511), (2,6043),
  (1,2417), (3,853), (2,379), (6,4547), (3,27281), (4,3163),
  (2,4217), (3,25301), (2,101203), (1,5783), (2,23131), (1,46261),
  (2,61681), (1,17623), (2,23497), (1,46993), (1,18797), (1,4177),
  (1,8353), (3,2179), (1,4357), (1,8713), (2,11617), (1,3319),
  (1,6637), (2,8849), (2,7079), (3,42473), (2,169891), (2,25169),
  (2,4027), (1,8053), (1,3221), (4,409), (4,3271), (5,10903),
  (2,14537), (2,58147), (1,116293), (2,1303), (3,7817), (2,31267),
  (1,62533), (1,25013), (2,14293), (3,12251), (1,8167), (1,16333)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check7 : verify block7 prefix7 = true := by decide +kernel

private def prefix8 := block7.foldl advance prefix7

private def block8 : List (ℕ × ℕ) := [
  (5,54443), (2,217771), (1,435541), (1,1061), (2,4243), (2,5657),
  (3,33941), (5,48487), (1,96973), (1,491), (5,4909), (1,9817),
  (2,4363), (3,26177), (2,104707), (1,3433), (4,947), (6,1033),
  (3,6197), (3,37181), (2,148723), (2,2003), (2,8011), (2,971),
  (4,863), (5,8629), (1,17257), (1,34513), (2,5113), (3,30677),
  (2,9439), (3,56633), (2,226531), (4,2801), (1,1867), (1,3733),
  (1,1493), (4,1327), (5,4423), (2,5897), (1,3931), (2,1747),
  (6,20963), (2,1181), (2,4723), (1,1889), (1,1259), (5,12589),
  (1,1481), (2,5923), (3,35537), (2,3467), (1,2311), (1,4621),
  (1,9241), (1,18481), (1,1607), (2,6427), (1,12853), (2,17137)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check8 : verify block8 prefix8 = true := by decide +kernel

private def prefix9 := block8.foldl advance prefix8

private def block9 : List (ℕ × ℕ) := [
  (1,34273), (1,13709), (5,137089), (1,274177), (1,42181), (1,2909),
  (4,7757), (1,5171), (4,13789), (4,110311), (1,5381), (2,21523),
  (1,8609), (4,2087), (5,509), (9,9161), (2,36643), (1,14657),
  (1,3257), (2,1861), (4,14887), (1,1567), (2,2089), (4,983),
  (4,2621), (5,26209), (3,157253), (2,629011), (2,4391), (4,1301),
  (5,13009), (1,26017), (4,41627), (1,27751), (1,55501), (1,10091),
  (3,12109), (6,145307), (2,581227), (1,1162453), (2,1549937), (1,147613),
  (2,196817), (2,2633), (2,10531), (1,21061), (2,28081), (2,37441),
  (2,49921), (3,11981), (2,2819), (4,7517), (1,5011), (4,40087),
  (1,80173), (1,32069), (1,21379), (2,5701), (3,6841)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check9 : verify block9 prefix9 = true := by decide +kernel

private def steps := block0 ++ (block1 ++ (block2 ++ (block3 ++ (block4 ++ (block5 ++ (block6 ++ (block7 ++ (block8 ++ (block9)))))))))

private theorem checked : verify steps [2] = true := by
  unfold steps
  refine combine _ _ _ check0 ?_
  refine combine _ _ _ check1 ?_
  refine combine _ _ _ check2 ?_
  refine combine _ _ _ check3 ?_
  refine combine _ _ _ check4 ?_
  refine combine _ _ _ check5 ?_
  refine combine _ _ _ check6 ?_
  refine combine _ _ _ check7 ?_
  refine combine _ _ _ check8 ?_
  exact check9

private theorem trace_spec (xs : List (ℕ × ℕ)) (i : ℕ) (h : verify xs (terms i) = true)
    (j : ℕ) : j ∈ xs.map Prod.fst ↔
      ∃ m, i+2 ≤ m ∧ m < i+2+xs.length ∧ k m = j := by
  induction xs generalizing i with
  | nil => simp; intros; omega
  | cons a xs ih =>
    obtain ⟨r,p⟩ := a
    rw [verify, Bool.and_eq_true] at h
    obtain ⟨hr,hp⟩ := step_ok _ _ _ h.1
    have hh : verify xs (terms (i+1)) = true := by
      rw [terms, hp]
      exact h.2
    have hk : k (i+2) = r := by simpa [k] using hr
    rw [List.map_cons, List.mem_cons, ih _ hh, List.length_cons]
    constructor
    · rintro (eq | ⟨m,hm,hu,he⟩)
      · exact ⟨i+2, le_rfl, by omega, hk.trans eq.symm⟩
      · exact ⟨m, by omega, by omega, he⟩
    · rintro ⟨m,hm,hu,he⟩
      by_cases eq : m = i+2
      · subst m
        exact Or.inl (he.symm.trans hk)
      · exact Or.inr ⟨m, by omega, by omega, he⟩

set_option maxRecDepth 8192 in
private theorem digits_ok :
    (steps.map Prod.fst).all (fun n => decide (n ≤ 9)) = true ∧
    [1,2,3,4,5,6,7,8,9].all (fun n => (steps.map Prod.fst).contains n) = true ∧
    steps.length = 599 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a174161_R1_H2_R1_H2_R1.H1 := by
  intro n j _ hu hl hj hjk
  obtain ⟨ha,hb,hlen⟩ := digits_ok
  have hn := (trace_spec steps 0 checked (k n)).mpr ⟨n, hl, by omega, rfl⟩
  have h9 : k n ≤ 9 := of_decide_eq_true (List.all_eq_true.mp ha _ hn)
  have hj' : j ∈ [1,2,3,4,5,6,7,8,9] := by simp only [List.mem_cons, List.not_mem_nil]; omega
  have hmem := List.contains_iff_mem.mp (List.all_eq_true.mp hb j hj')
  obtain ⟨m,hm,_,he⟩ := (trace_spec steps 0 checked j).mp hmem
  exact ⟨m,hm,he⟩
