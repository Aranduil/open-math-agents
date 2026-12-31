import OMAReductions.R_oeis_a113191_R1_H4_R1

/-!
# Two-index congruences for higher powers in differences of Lucas numbers

The first four prime exponents have short lists of possible index pairs.
For all primes above five a second sieve eliminates most bases up to 80.
All bit sets are certified inside the proofs. The hypotheses retain only
the cases surviving the relevant sieves.
-/

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A113191
-- Continuing the odd-gap reduction by @MBimrose.

namespace OMA.R_oeis_a113191_R1_H4_R1_H2_R2
open OMA.S_oeis_a113191 (lucas)
open Nat (fib)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem low (n m a p : ℕ) (opp : n%2 ≠ m%2)
    (he : lucas m=lucas n+a^p) :
    (p=5 → ((n+7)%300,(m+7)%300) ∈ ([(7,8),(8,7),(9,10),(10,9),(5,10),(10,5),(9,0),(0,9),(5,0),(0,5)] : List (ℕ × ℕ))) ∧
    (p=7 → ((n+7)%420,(m+7)%420) ∈ ([(7,8),(8,7),(9,10),(10,9),(5,10),(10,5)] : List (ℕ × ℕ))) ∧
    (p=11 → ((n+7)%660,(m+7)%660) ∈ ([(7,8),(8,7),(9,10),(10,9),(5,10),(10,5)] : List (ℕ × ℕ))) ∧
    (p=13 → (n%390,m%390) ∈ ([(0,1),(1,0),(2,3),(3,2),(3,388),(194,197),(196,197),(197,194),(197,196),(388,3)] : List (ℕ × ℕ))) := by
  let pair : ℕ → ℕ → ℕ × ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ × ℕ) (fun _ => (0,1)) fun _ recu n =>
      let (x,y) := recu (n/2)
      let z := x*(x+2*y)
      let w := x*x+y*y
      if n%2=0 then (z,w) else (z+w,z)
  have pair_ok (s n : ℕ) (hn : n<2^s) :
      (pair s n).1 = fib n ∧ (pair s n).1 + (pair s n).2 = fib (n+1) := by
    induction s generalizing n with
    | zero =>
      have : n=0 := by simpa using hn
      subst n
      simp [pair]
    | succ s ih =>
      rw [pow_succ] at hn
      have h := ih (n/2) (by omega)
      have unroll : pair (s+1) n =
          (let (x,y) := pair s (n/2)
           let z := x*(x+2*y)
           let w := x*x+y*y
           if n%2=0 then (z,w) else (z+w,z)) := rfl
      rw [unroll]
      generalize hm : n/2 = k at h ⊢
      generalize hp : pair s k = v at h ⊢
      obtain ⟨x,y⟩ := v
      dsimp only at h ⊢
      by_cases e : n%2=0
      · simp only [if_pos e]
        rw [show n=2*k by omega,Nat.fib_two_mul,Nat.fib_two_mul_add_one,
          ← h.1,← h.2,show 2*(x+y)-x=x+2*y by omega]
        constructor <;> ring
      · simp only [if_neg e]
        rw [show n=2*k+1 by omega,Nat.fib_add_two,Nat.fib_two_mul,
          Nat.fib_two_mul_add_one,← h.1,← h.2,show 2*(x+y)-x=x+2*y by omega]
        constructor <;> ring

  let L (n : ℕ) : ℕ :=
    let z := pair 11 n
    z.1+2*z.2

  have L_ok (n : ℕ) (hn : n<2^11) : L n = lucas n := by
    have eq (k : ℕ) : lucas k + fib k = 2*fib (k+1) := by
      induction k using Nat.twoStepInduction with
      | zero => rfl
      | one => rfl
      | more j ih jh =>
        rw [show lucas (j+2) = lucas j + lucas (j+1) from rfl,
          Nat.fib_add_two, show j+2+1=j+1+2 by omega, Nat.fib_add_two]
        omega
    have := eq n
    obtain ⟨h,g⟩ := pair_ok 11 n hn
    dsimp only [L]
    omega

  let valid (r T : ℕ) (z : ℕ × ℕ) : Bool :=
    decide (2 < z.1 ∧ L T%z.1=2 ∧ L (T+1)%z.1=1) &&
      Nat.allLTTR z.1 fun b _ => z.2.testBit (b^r % z.1)

  have reduce (p T : ℕ) (ht : 0<T) (bound : T+1<2^11) (hp : 2<p)
      (h0 : L T%p=2) (h1 : L (T+1)%p=1) (u : ℕ) :
      L (u%T) ≡ lucas u [MOD p] := by
    rw [L_ok T (by omega)] at h0
    rw [L_ok (T+1) bound] at h1
    have step (i : ℕ) : lucas (T+i) ≡ lucas i [MOD p] := by
      induction i using Nat.twoStepInduction with
      | zero =>
        change lucas T%p = 2%p
        rwa [Nat.mod_eq_of_lt hp]
      | one =>
        change lucas (T+1)%p = 1%p
        rwa [Nat.mod_eq_of_lt (by omega : 1<p)]
      | more i hi hj =>
        rw [← Nat.add_assoc]
        exact hi.add hj
    have many (i : ℕ) : lucas (u%T) ≡ lucas (u%T+T*i) [MOD p] := by
      induction i with
      | zero => simp [Nat.ModEq]
      | succ i ih =>
        rw [Nat.mul_succ,← Nat.add_assoc, Nat.add_comm _ T]
        exact ih.trans (step _).symm
    rw [L_ok _ ((Nat.mod_lt u ht).trans (by omega))]
    simpa only [Nat.mod_add_div] using many (u/T)

  let passes (n m : ℕ) (z : ℕ × ℕ) : Bool :=
    z.2.testBit ((L m%z.1+z.1-L n%z.1)%z.1)

  have passes_of_solution (r n m a T : ℕ) (e : lucas m=lucas n+a^r)
      (ht : 0<T) (bound : T+1<2^11) (z : ℕ × ℕ) (ok : valid r T z = true) :
      passes (n%T) (m%T) z = true := by
    obtain ⟨p,mask⟩ := z
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨hp,h0,h1⟩ := of_decide_eq_true left
    have red := reduce p T ht bound hp h0 h1
    have h' : (L (m%T)%p+p-L (n%T)%p)%p = a^r%p := by
      apply Nat.ModEq.add_right_cancel ((Nat.mod_modEq _ _).trans (red n))
      rw [Nat.sub_add_cancel (by have := Nat.mod_lt (L (n%T)) (by omega : 0<p); omega)]
      have v := red m
      rw [e, Nat.add_comm] at v
      exact (show L (m%T)%p+p ≡ L (m%T) [MOD p] by
        rw [Nat.ModEq,Nat.add_mod_right,Nat.mod_mod]).trans v
    have ok' := Nat.allLTTR_eq_true.mp right (a%p) (Nat.mod_lt _ (by omega : 0<p))
    change mask.testBit ((L (m%T)%p+p-L (n%T)%p)%p) = true
    rw [h',Nat.pow_mod]
    exact ok'


  have lift_pair (r n m a d f : ℕ) (eq : lucas m=lucas n+a^r)
      (pos : 0<d*f) (bound : d*f+1<2^11) (S R M : List (ℕ × ℕ))
      (mem : (n%d,m%d) ∈ S) (good : M.all (valid r (d*f)) = true)
      (cert : (S.all fun z => Nat.allLTTR f fun i _ => Nat.allLTTR f fun j _ =>
          let u := z.1+d*i
          let v := z.2+d*j
          if M.all (passes u v) then decide ((u,v) ∈ R) else true) = true) :
      (n%(d*f),m%(d*f)) ∈ R := by
    have hf : 0 < f := Nat.pos_of_mul_pos_left pos
    have h := List.all_eq_true.mp cert _ mem
    have k := Nat.allLTTR_eq_true.mp h (n/d%f) (Nat.mod_lt _ hf)
    have l := Nat.allLTTR_eq_true.mp k (m/d%f) (Nat.mod_lt _ hf)
    dsimp only at l
    rw [← Nat.mod_mul,←Nat.mod_mul] at l
    have hy : M.all (passes (n%(d*f)) (m%(d*f))) = true :=
      List.all_eq_true.mpr fun z hz =>
        passes_of_solution r n m a (d*f) eq pos bound _ (List.all_eq_true.mp good z hz)
    rw [if_pos hy] at l
    exact of_decide_eq_true l


  let C2 : List (ℕ × ℕ) := [(0,1),(1,0)]
  have h2 : (n%2,m%2) ∈ C2 := by
    simp only [C2,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
    omega
  refine ⟨?_ , ?_ , ?_ , ?_ ⟩
  · intro hp
    have heq := he
    rw [hp] at heq
    let C10 : List (ℕ × ℕ) :=
      [(0,1),(1,0),(2,3),(3,2),(3,8),(4,7),
      (6,7),(7,4),(7,6),(8,3)]
    let M10 : List (ℕ × ℕ) :=
      [(11,0x403)]
    have h10 : (n%10,m%10) ∈ C10 := by
      refine lift_pair 5 n m a 2 5 heq (by decide) (by decide) C2 C10 M10 h2 ?_ ?_
      · decide +kernel
      · decide +kernel
    let C30 : List (ℕ × ℕ) :=
      [(0,1),(1,0),(2,3),(2,23),(3,2),(3,28),
      (4,17),(14,17),(16,17),(17,4),(17,14),(17,16),
      (17,26),(23,2),(23,28),(26,17),(28,3),(28,23)]
    let M30 : List (ℕ × ℕ) :=
      [(31,0x46000063)]
    have h30 : (n%30,m%30) ∈ C30 := by
      refine lift_pair 5 n m a 10 3 heq (by decide) (by decide) C10 C30 M30 h10 ?_ ?_
      · decide +kernel
      · decide +kernel
    let C60 : List (ℕ × ℕ) :=
      [(0,1),(1,0),(2,3),(2,53),(3,2),(3,58),
      (23,28),(23,32),(28,23),(28,33),(30,31),(31,30),
      (32,23),(32,33),(33,28),(33,32),(53,2),(53,58),
      (58,3),(58,53)]
    let M60 : List (ℕ × ℕ) :=
      [(25,0x1040083),
       (61,0x1005810120206803)]
    have h60 : (n%60,m%60) ∈ C60 := by
      refine lift_pair 5 n m a 30 2 heq (by decide) (by decide) C30 C60 M60 h30 ?_ ?_
      · decide +kernel
      · decide +kernel
    let C120 : List (ℕ × ℕ) :=
      [(0,1),(1,0),(2,3),(2,113),(3,2),(3,118),
      (53,58),(53,62),(58,53),(58,63),(60,61),(61,60),
      (62,53),(62,63),(63,58),(63,62),(113,2),(113,118),
      (118,3),(118,113)]
    let M120 : List (ℕ × ℕ) :=
      [(9,0x1b7),
       (41,0x1410800420b)]
    have h120 : (n%120,m%120) ∈ C120 := by
      refine lift_pair 5 n m a 60 2 heq (by decide) (by decide) C60 C120 M120 h60 ?_ ?_
      · decide +kernel
      · decide +kernel
    let C600 : List (ℕ × ℕ) :=
      [(0,1),(1,0),(2,3),(2,593),(3,2),(3,598),
      (293,298),(293,302),(298,293),(298,303),(300,301),(301,300),
      (302,293),(302,303),(303,298),(303,302),(593,2),(593,598),
      (598,3),(598,593)]
    let M600 : List (ℕ × ℕ) :=
      [(101,0x10889000225200129100024443),
       (151,0x68809100c2020010a018050800404300890117),
       (601,0x110119322100001410420148141802210202004824d028501040408141190680000013415040082a0b2000000582620a0408082028502c9048010102110060a04a010820a00002113262023)]
    have h600 : (n%600,m%600) ∈ C600 := by
      refine lift_pair 5 n m a 120 5 heq (by decide) (by decide) C120 C600 M600 h120 ?_ ?_
      · decide +kernel
      · decide +kernel
    have finish : (C600.all fun z => decide (((z.1+7)%300,(z.2+7)%300) ∈ ([(7,8),(8,7),(9,10),(10,9),(5,10),(10,5),(9,0),(0,9),(5,0),(0,5)] : List (ℕ × ℕ)))) = true := by decide +kernel
    have h := of_decide_eq_true (List.all_eq_true.mp finish _ h600)
    dsimp only at h
    have project (x : ℕ) : (x%600+7)%300=(x+7)%300 :=
      ((Nat.mod_modEq x 600).of_dvd (by decide : 300 ∣ 600)).add_right 7
    rwa [project,project] at h
  · intro hp
    have heq := he
    rw [hp] at heq
    let C14 : List (ℕ × ℕ) :=
      [(0,1),(1,0),(1,6),(1,8),(2,3),(3,2),
      (3,12),(6,1),(6,9),(8,1),(8,9),(9,6),
      (9,8),(12,3)]
    let M14 : List (ℕ × ℕ) :=
      [(29,0x10021003)]
    have h14 : (n%14,m%14) ∈ C14 := by
      refine lift_pair 7 n m a 2 7 heq (by decide) (by decide) C2 C14 M14 h2 ?_ ?_
      · decide +kernel
      · decide +kernel
    let C42 : List (ℕ × ℕ) :=
      [(0,1),(1,0),(2,3),(2,17),(3,2),(3,12),
      (3,30),(3,40),(6,23),(12,3),(17,2),(17,40),
      (20,23),(22,23),(23,6),(23,20),(23,22),(23,36),
      (30,3),(36,23),(40,3),(40,17)]
    let M42 : List (ℕ × ℕ) :=
      [(211,0x40231500000001040124100008910000824802080000000a8c403)]
    have h42 : (n%42,m%42) ∈ C42 := by
      refine lift_pair 7 n m a 14 3 heq (by decide) (by decide) C14 C42 M42 h14 ?_ ?_
      · decide +kernel
      · decide +kernel
    let C84 : List (ℕ × ℕ) :=
      [(0,1),(1,0),(2,3),(3,2),(3,82),(40,45),
      (42,43),(43,42),(44,45),(45,40),(45,44),(82,3)]
    let M84 : List (ℕ × ℕ) :=
      [(421,0x100303010c82000004110802000400002000a242581101020100000020102022069091400100000800100422080000104c20303003)]
    have h84 : (n%84,m%84) ∈ C84 := by
      refine lift_pair 7 n m a 42 2 heq (by decide) (by decide) C42 C84 M84 h42 ?_ ?_
      · decide +kernel
      · decide +kernel
    let C420 : List (ℕ × ℕ) :=
      [(0,1),(0,253),(1,0),(2,3),(3,2),(3,418),
      (43,210),(208,213),(210,43),(210,211),(211,210),(212,213),
      (213,208),(213,212),(253,0),(418,3)]
    let M420 : List (ℕ × ℕ) :=
      [(71,0x440240400002024023),
       (911,0x401231030101a0004000800002900a4080000020082000004a0050140041000c102080000026000029260600484610031020000a0804240000000024201050000408c008621200606494000064000001040830008200280a00520000041004000001025009400001000200058080c08c4803)]
    have h420 : (n%420,m%420) ∈ C420 := by
      refine lift_pair 7 n m a 84 5 heq (by decide) (by decide) C84 C420 M420 h84 ?_ ?_
      · decide +kernel
      · decide +kernel
    let C840 : List (ℕ × ℕ) :=
      [(0,1),(1,0),(2,3),(3,2),(3,838),(418,423),
      (420,421),(421,420),(422,423),(423,418),(423,422),(838,3)]
    let M840 : List (ℕ × ℕ) :=
      [(2521,0x100000284008000218520000119211002501008043018021d01010082000020448008000403000003c0080802a0000400020100810040400050f000408800008009000007040208020000000082468301100018046008010000000008a2021881008c20021d090264400204048016108100200402311002210200f800280200810010000000028de0208080010000090801000004520010044080000002850000000408802001288000020042400002000404101ec500000000200204010050007c010211002231008010020421a00480810008990242e10010c40204610114400000000200401880600022030589040000000100410083800002400400004408003c280008080204020100008000150040400f00000300800040048810000104020202e10060308040202900221262000012861000040085000003)]
    have h840 : (n%840,m%840) ∈ C840 := by
      refine lift_pair 7 n m a 420 2 heq (by decide) (by decide) C420 C840 M840 h420 ?_ ?_
      · decide +kernel
      · decide +kernel
    have finish : (C840.all fun z => decide (((z.1+7)%420,(z.2+7)%420) ∈ ([(7,8),(8,7),(9,10),(10,9),(5,10),(10,5)] : List (ℕ × ℕ)))) = true := by decide +kernel
    have h := of_decide_eq_true (List.all_eq_true.mp finish _ h840)
    dsimp only at h
    have project (x : ℕ) : (x%840+7)%420=(x+7)%420 :=
      ((Nat.mod_modEq x 840).of_dvd (by decide : 420 ∣ 840)).add_right 7
    rwa [project,project] at h
  · intro hp
    have heq := he
    rw [hp] at heq
    let C22 : List (ℕ × ℕ) :=
      [(0,1),(1,0),(2,3),(3,2),(3,8),(3,14),
      (3,20),(6,9),(6,21),(8,3),(8,17),(9,6),
      (9,16),(10,13),(12,13),(13,10),(13,12),(14,3),
      (14,17),(16,9),(16,21),(17,8),(17,14),(20,3),
      (21,6),(21,16)]
    let M22 : List (ℕ × ℕ) :=
      [(199,0x40001480041000200000000c00300000000400082001280003)]
    have h22 : (n%22,m%22) ∈ C22 := by
      refine lift_pair 11 n m a 2 11 heq (by decide) (by decide) C2 C22 M22 h2 ?_ ?_
      · decide +kernel
      · decide +kernel
    let C44 : List (ℕ × ℕ) :=
      [(0,1),(1,0),(2,3),(3,2),(3,42),(20,25),
      (22,23),(23,22),(24,25),(25,20),(25,24),(42,3)]
    let M44 : List (ℕ × ℕ) :=
      [(89,0x10020000090002400001003)]
    have h44 : (n%44,m%44) ∈ C44 := by
      refine lift_pair 11 n m a 22 2 heq (by decide) (by decide) C22 C44 M44 h22 ?_ ?_
      · decide +kernel
      · decide +kernel
    let C220 : List (ℕ × ℕ) :=
      [(0,1),(1,0),(2,3),(3,2),(3,218),(108,113),
      (110,111),(111,110),(112,113),(113,108),(113,112),(218,3)]
    let M220 : List (ℕ × ℕ) :=
      [(121,0x141000040020000000001000800020b),
       (331,0x68808001800000028010100000000008800002000600040000110000000000808014000000180010117)]
    have h220 : (n%220,m%220) ∈ C220 := by
      refine lift_pair 11 n m a 44 5 heq (by decide) (by decide) C44 C220 M220 h44 ?_ ?_
      · decide +kernel
      · decide +kernel
    let C660 : List (ℕ × ℕ) :=
      [(0,1),(0,221),(1,0),(2,3),(3,2),(3,218),
      (3,442),(3,658),(108,113),(108,553),(110,111),(111,110),
      (111,550),(112,333),(113,108),(113,552),(218,3),(220,441),
      (221,0),(222,223),(222,443),(223,222),(223,438),(328,333),
      (330,331),(330,551),(331,330),(332,333),(333,112),(333,328),
      (333,332),(333,548),(438,223),(438,443),(440,441),(441,220),
      (441,440),(442,3),(443,222),(443,438),(548,333),(550,111),
      (551,330),(552,113),(552,553),(553,108),(553,552),(658,3)]
    let M660 : List (ℕ × ℕ) :=
      [(8,0xab)]
    have h660 : (n%660,m%660) ∈ C660 := by
      refine lift_pair 11 n m a 220 3 heq (by decide) (by decide) C220 C660 M660 h220 ?_ ?_
      · decide +kernel
      · decide +kernel
    let C1320 : List (ℕ × ℕ) :=
      [(0,1),(1,0),(2,3),(3,2),(3,1318),(658,663),
      (660,661),(661,660),(662,663),(663,658),(663,662),(1318,3)]
    let M1320 : List (ℕ × ℕ) :=
      [(1321,0x1a2030002800000022000000000100003120010005000000000400080014000038082000111840000088000000000401010000800040020010000884000000012a000200600040000c080a008000000000020301000000000004014040c0000800180100015200000000844000200100080004000202008000000000440000086220001040700000a0004000800000000280020012300002000000000110000000500030117)]
    have h1320 : (n%1320,m%1320) ∈ C1320 := by
      refine lift_pair 11 n m a 660 2 heq (by decide) (by decide) C660 C1320 M1320 h660 ?_ ?_
      · decide +kernel
      · decide +kernel
    have finish : (C1320.all fun z => decide (((z.1+7)%660,(z.2+7)%660) ∈ ([(7,8),(8,7),(9,10),(10,9),(5,10),(10,5)] : List (ℕ × ℕ)))) = true := by decide +kernel
    have h := of_decide_eq_true (List.all_eq_true.mp finish _ h1320)
    dsimp only at h
    have project (x : ℕ) : (x%1320+7)%660=(x+7)%660 :=
      ((Nat.mod_modEq x 1320).of_dvd (by decide : 660 ∣ 1320)).add_right 7
    rwa [project,project] at h
  · intro hp
    have heq := he
    rw [hp] at heq
    let C26 : List (ℕ × ℕ) :=
      [(0,1),(1,0),(2,3),(3,2),(3,8),(3,18),
      (3,24),(4,15),(6,15),(6,19),(8,3),(8,13),
      (9,10),(9,16),(10,9),(10,15),(10,17),(12,13),
      (12,15),(13,8),(13,12),(13,14),(13,18),(14,13),
      (14,15),(15,4),(15,6),(15,10),(15,12),(15,14),
      (15,16),(15,20),(15,22),(16,9),(16,15),(16,17),
      (17,10),(17,16),(18,3),(18,13),(19,6),(19,20),
      (20,15),(20,19),(22,15),(24,3)]
    let M26 : List (ℕ × ℕ) :=
      [(521,0x11020010100440024000000000200001010020000100000000408051000400000000000080022804080000000200001002020000100000000009000880202001023)]
    have h26 : (n%26,m%26) ∈ C26 := by
      refine lift_pair 13 n m a 2 13 heq (by decide) (by decide) C2 C26 M26 h2 ?_ ?_
      · decide +kernel
      · decide +kernel
    let C78 : List (ℕ × ℕ) :=
      [(0,1),(1,0),(2,3),(3,2),(3,76),(38,41),
      (40,41),(41,38),(41,40),(76,3)]
    let M78 : List (ℕ × ℕ) :=
      [(79,0x40000180000001800003),
       (859,0x40051800003200842000008000000000100000000040000010040200640001000c040004000800400000000800400008001280000000000000148001000020010000000020010002000203000800026004020080000020000000008000000000100000421004c000018a003)]
    have h78 : (n%78,m%78) ∈ C78 := by
      refine lift_pair 13 n m a 26 3 heq (by decide) (by decide) C26 C78 M78 h26 ?_ ?_
      · decide +kernel
      · decide +kernel
    let C390 : List (ℕ × ℕ) :=
      [(0,1),(1,0),(2,3),(3,2),(3,388),(194,197),
      (196,197),(197,194),(197,196),(388,3)]
    let M390 : List (ℕ × ℕ) :=
      [(131,0x400000000020042402420040000000003),
       (1951,0x400c000010010022000d1000200000000010830800400004000000110200020020000010000020048020000008002000084000000800000001000080000000200000002008000880000000101020000008000000048000809400160000802020010000000266001000000000008000008008900800000a30100000080c50000010091001000001000000000008006640000000800404010000680029010001200000001000000408080000000110001004000000040000000100008000000010000002100004001000000401200400000800000400400040880000002000020010c10800000000040008b0004400800800003003)]
    have h390 : (n%390,m%390) ∈ C390 := by
      refine lift_pair 13 n m a 78 5 heq (by decide) (by decide) C78 C390 M390 h78 ?_ ?_
      · decide +kernel
      · decide +kernel
    exact h390

/- The prime exponent need only be larger than five.
For the modulus 614045520 the Lucas period divides 120, as does the
eventual power period of every tested base. Four bit sets give a
separating test on residues. We verify both sides of this test. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem bases (n m a p : ℕ) (opp : n%2 ≠ m%2)
    (he : lucas m=lucas n+a^p) (pr : p.Prime) (big : 5<p) :
    80<a ∨ a ∈ ([1,7,9,11,13,17,19,27,29,31,32,43,47,73,79] : List ℕ) := by
  by_cases huge : 80<a
  · exact Or.inl huge
  right
  by_contra absent
  let pair : ℕ → ℕ → ℕ × ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ × ℕ) (fun _ => (0,1)) fun _ recu n =>
      let (x,y) := recu (n/2)
      let z := x*(x+2*y)
      let w := x*x+y*y
      if n%2=0 then (z,w) else (z+w,z)
  have pair_ok (s n : ℕ) (hn : n<2^s) :
      (pair s n).1 = fib n ∧ (pair s n).1 + (pair s n).2 = fib (n+1) := by
    induction s generalizing n with
    | zero =>
      have : n=0 := by simpa using hn
      subst n
      simp [pair]
    | succ s ih =>
      rw [pow_succ] at hn
      have h := ih (n/2) (by omega)
      have unroll : pair (s+1) n =
          (let (x,y) := pair s (n/2)
           let z := x*(x+2*y)
           let w := x*x+y*y
           if n%2=0 then (z,w) else (z+w,z)) := rfl
      rw [unroll]
      generalize hm : n/2 = k at h ⊢
      generalize hp : pair s k = v at h ⊢
      obtain ⟨x,y⟩ := v
      dsimp only at h ⊢
      by_cases e : n%2=0
      · simp only [if_pos e]
        rw [show n=2*k by omega,Nat.fib_two_mul,Nat.fib_two_mul_add_one,
          ← h.1,← h.2,show 2*(x+y)-x=x+2*y by omega]
        constructor <;> ring
      · simp only [if_neg e]
        rw [show n=2*k+1 by omega,Nat.fib_add_two,Nat.fib_two_mul,
          Nat.fib_two_mul_add_one,← h.1,← h.2,show 2*(x+y)-x=x+2*y by omega]
        constructor <;> ring

  let L (n : ℕ) : ℕ :=
    let z := pair 7 n
    z.1+2*z.2

  have L_ok (n : ℕ) (hn : n<2^7) : L n = lucas n := by
    have eq (k : ℕ) : lucas k + fib k = 2*fib (k+1) := by
      induction k using Nat.twoStepInduction with
      | zero => rfl
      | one => rfl
      | more j ih jh =>
        rw [show lucas (j+2) = lucas j + lucas (j+1) from rfl,
          Nat.fib_add_two, show j+2+1=j+1+2 by omega, Nat.fib_add_two]
        omega
    have := eq n
    obtain ⟨h,g⟩ := pair_ok 7 n hn
    dsimp only [L]
    omega

  have reduce (p T : ℕ) (ht : 0<T) (bound : T+1<2^7) (hp : 2<p)
      (h0 : L T%p=2) (h1 : L (T+1)%p=1) (u : ℕ) :
      L (u%T) ≡ lucas u [MOD p] := by
    rw [L_ok T (by omega)] at h0
    rw [L_ok (T+1) bound] at h1
    have step (i : ℕ) : lucas (T+i) ≡ lucas i [MOD p] := by
      induction i using Nat.twoStepInduction with
      | zero =>
        change lucas T%p = 2%p
        rwa [Nat.mod_eq_of_lt hp]
      | one =>
        change lucas (T+1)%p = 1%p
        rwa [Nat.mod_eq_of_lt (by omega : 1<p)]
      | more i hi hj =>
        rw [← Nat.add_assoc]
        exact hi.add hj
    have many (i : ℕ) : lucas (u%T) ≡ lucas (u%T+T*i) [MOD p] := by
      induction i with
      | zero => simp [Nat.ModEq]
      | succ i ih =>
        rw [Nat.mul_succ,← Nat.add_assoc, Nat.add_comm _ T]
        exact ih.trans (step _).symm
    rw [L_ok _ ((Nat.mod_lt u ht).trans (by omega))]
    simpa only [Nat.mod_add_div] using many (u/T)


  let check (z : ℕ) : Bool :=
    (0xa00020102840020400c000800800040601008000201080040080008c00000000810200008400a0000004020000001000000400020100000040000040082580000010300006060000010280100a0c020310244000000880682400004008140c00000240494223000e040003018044201004000801028470201008040e075000002208080402004280400040288620a30300000800080300008800423000088022000181420848020400831000002000000042000000000000104001000108540050000800014000440000000500119001060208084201000084402050a80c010000088020018204040010804020282c0e00001009c229140806020788e8e0201000000200800010300000064000d00010600c8001000000401200050001010100842480480040000002042420000800280418010000000a000201800102102000000a10010080a01004000004000000201014c008000001c00a01008c0010020004001420000003000440201408104001400040135dbedf6737c16d54535 : ℕ).testBit (z%3069) &&
    (0x20010021a02920212221082100018009200128000801a00108090001080120010809880100212aa100200801008180a00801aa2900210021080102012000008100210003208980098001800100038801080100810021020108090089200900090029000100010a810009200908212201008100a1222900012081002180202021200300812021008008000003208108a90001000100010083080100008021800100098081000108a1800100830001000188202221a02100810021a88100a10001000100210089082b8009aa0100810009220900800001000b0001008900210021880000212009a0038001a00100010083a00920a12021002b0003200980838801002100030009208900890a0120010809280108212801080320292001008320010081000100010001080300230081000100812001802102812001020100812821a00928810001208380810a0980010801000908a10001000900012021008100018001a8890a098221002120810a03880b008100010081800a08a1000180090801000128090001088b000900010003008180018001002100a1020100830009002b22010a81080300290021002900a1a0010089808120090001080328032803002100a100010021008b880100012000002108010801088100012083008100010081808b02a10221a008080100010821a8890021000100810809000100010001088100090209800108030001822980810009000180a3002320010001000980010001208b000108090809a021808b0001280320210003200100010a0100a108810001800380818082080180098001200300090001000128210281000008090081808100898809000120030001208ba8a3222b0a830021 : ℕ).testBit (z%5024) &&
    (0xe80c44c1360915a0043001b0214444881589a08858348508005632a108a41a1078482901402a4321524c8380503a93d2004479590ac181700084080002200320782ea023312494ea02959809120100a81c400049270e825900c42030138658540848ca473126852242082300700ac8742a045a3c0c910823310102015014c0312658d807e0331004200000060104764881065108368c200020ba049121100c9086008450468a209c01019d23140040c5165309405204311838315c10f250900880d8f81198019200002a02c0594086a6084004a180000574b14459c2d854336084420808412120b6311420104400885290c0006ea80402c53333111708a610838647002824008520c0118460c022074460802e8081622998c57082284008c720502902d59c064020a0309001c821110b10039a8010ec80408804520081342028540412a11d82043b088c2a8011022001255612209400200021150b081106120270002802187c1444e602278c78a0418308d00a4c299b12a38004a0820286032406604193a2d623421010511011002282104c3309004b18eb40001113e0c0c011882854c398122412d10562002a82001d54509012ab244280c8300c042a180391501230900c0046a8208040492490890c4a5092c1b110a00028000321988120400441ec80a610c5210cf1c1f82056113a1946827b0185e0025004a4d71444428080a0023e1104201449a40d20ebe8b22b2922f18f3d : ℕ).testBit (z%4265) &&
    (0x3114804e400442532a4d54565e21c000419a31306001a94d75a100313191199343057c447120c811250c5300ca486016400f4941d131c8729220a40100830764315e45d0545448c78a04044421190142044024000011136154550d03550970d85955e8e077829104240810c10015255957015520268d658a53824a54884e448c0119a40c8866535903a9e9ba2110400380d274605d40180391587c42140228102653010152162298105a57ce504d4cc81030838224e65535f0198885841a04264778a503759400d05ac9bc8251529c2057193de404093844697480485002ce24803714d9198389b1b0c212010244948a55c51f7874032404208595813881440054b15230914081c14113021046161c45430055874131b005003f2346a5142cd6946b0340015404300d2056042c821988546710141764043a5d4c86701145316e101063c3015f4408679f92402470d265f8665402831349644ea048c6a1258240104070840440303a44a4c54c0b80cd0713f4044315344704010554114815eed068215457561ac006bda605ee353e1a61146370042228b512208931290802144c83318bb9e3e27d82858863 : ℕ).testBit (z%3414)

  let N : ℕ := 614045520
  let skip : List ℕ := [1,7,9,11,13,17,19,27,29,31,32,43,47,73,79]
  have powTests : (Nat.allLTTR 81 fun x _ =>
      if x ∈ skip then true else
      decide (x^5 % N = x^125 % N) &&
      Nat.allLTTR 120 fun t _ =>
        if (5+t)%2=0 ∨ (5+t)%3=0 ∨ (5+t)%5=0 then true
        else check (x^(5+t) % N)) = true := by decide +kernel
  have lTests : (Nat.allLTTR 120 fun x _ => Nat.allLTTR 120 fun y _ =>
      if x%2=y%2 then true else
      !(check ((L y%N+N-L x%N)%N))) = true := by decide +kernel
  have red := reduce N 120 (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  have positive : 0<N := by decide
  have diff : (L (m%120)%N+N-L (n%120)%N)%N = a^p%N := by
    apply Nat.ModEq.add_right_cancel ((Nat.mod_modEq _ _).trans (red n))
    rw [Nat.sub_add_cancel (by have := Nat.mod_lt (L (n%120)) positive; omega)]
    have v := red m
    rw [he, Nat.add_comm] at v
    exact (show L (m%120)%N+N ≡ L (m%120) [MOD N] by
      rw [Nat.ModEq,Nat.add_mod_right,Nat.mod_mod]).trans v
  have neg := Nat.allLTTR_eq_true.mp
    (Nat.allLTTR_eq_true.mp lTests _ (Nat.mod_lt n (by decide : 0<120)))
    _ (Nat.mod_lt m (by decide : 0<120))
  have even : n%120%2 ≠ m%120%2 := by omega
  rw [if_neg even,diff] at neg
  have pos := Nat.allLTTR_eq_true.mp powTests a (by omega)
  rw [if_neg (show a ∉ skip from absent)] at pos
  obtain ⟨per,valid⟩ := Bool.and_eq_true_iff.mp pos
  have start : a^5 ≡ a^125 [MOD N] := of_decide_eq_true per
  let t := (p-5)%120
  have lift (k : ℕ) : a^(5+t) ≡ a^(5+t+120*k) [MOD N] := by
    induction k with
    | zero => simp [Nat.ModEq]
    | succ k ih =>
      apply ih.trans
      rw [show 5+t+120*k=5+(t+120*k) by omega,
          show 5+t+120*(k+1)=125+(t+120*k) by omega, pow_add a 5, pow_add a 125]
      exact start.mul_right _
  have h := lift ((p-5)/120)
  have decomp : 5+t+120*((p-5)/120)=p := by unfold t; omega
  rw [decomp] at h
  have no : ¬((5+t)%2=0 ∨ (5+t)%3=0 ∨ (5+t)%5=0) := by
    intro ha
    rcases ha with ha|ha|ha
    · have := pr.eq_one_or_self_of_dvd 2 (by omega)
      omega
    · have := pr.eq_one_or_self_of_dvd 3 (by omega)
      omega
    · have := pr.eq_one_or_self_of_dvd 5 (by omega)
      omega
  have yes := Nat.allLTTR_eq_true.mp valid t (Nat.mod_lt _ (by decide))
  rw [if_neg no,show a^(5+t)%N=a^p%N from h] at yes
  rw [yes] at neg
  contradiction


/- Fifth powers. The exceptional residues involving 0 after translation
by 7 are retained, including the pattern from L(2) - L(-7) = 32. -/
def H1 : Prop :=
  ∀ n k a : ℕ, ¬ IsSquare a → 27 < a ^ 5 → 1 ≤ k →
    let m := n + (2*k+3)
    (lucas m + 8 - lucas n) % 8 ∉ ({2,4,6} : Finset ℕ) →
    ((n+7)%300,(m+7)%300) ∈
      ([(7,8),(8,7),(9,10),(10,9),(5,10),(10,5),(9,0),(0,9),(5,0),(0,5)] : List (ℕ × ℕ)) →
    lucas m ≠ lucas n + a ^ 5

/- The remaining primes up to 13. -/
def H2 : Prop :=
  ∀ n k a p : ℕ, p.Prime → 5 < p → p ≤ 13 → ¬ IsSquare a → 27 < a ^ p → 1 ≤ k →
    let m := n + (2*k+3)
    (lucas m + 8 - lucas n) % 8 ∉ ({2,4,6} : Finset ℕ) →
    (80 < a ∨ a ∈ ([7,11,13,17,19,27,29,31,32,43,47,73,79] : List ℕ)) →
    (p=7 → ((n+7)%420,(m+7)%420) ∈ ([(7,8),(8,7),(9,10),(10,9),(5,10),(10,5)] : List (ℕ × ℕ))) →
    (p=11 → ((n+7)%660,(m+7)%660) ∈ ([(7,8),(8,7),(9,10),(10,9),(5,10),(10,5)] : List (ℕ × ℕ))) →
    (p=13 → (n%390,m%390) ∈
      ([(0,1),(1,0),(2,3),(3,2),(3,388),(194,197),(196,197),(197,194),(197,196),(388,3)] : List (ℕ × ℕ))) →
    lucas m ≠ lucas n + a ^ p

/- Large prime exponents. -/
def H3 : Prop :=
  ∀ n k a p : ℕ, p.Prime → 13 < p → ¬ IsSquare a → 27 < a ^ p → 1 ≤ k →
    (lucas (n + (2*k+3)) + 8 - lucas n) % 8 ∉ ({2,4,6} : Finset ℕ) →
    (80 < a ∨ a ∈ ([7,11,13,17,19,27,29,31,32,43,47,73,79] : List ℕ)) →
    lucas (n + (2*k+3)) ≠ lucas n + a ^ p

theorem main : H1 → H2 → H3 → OMA.R_oeis_a113191_R1_H4_R1.H2 := by
  intro h₁ h₂ h₃ n k a p pr hp ns gt hk good e
  have opp : n%2 ≠ (n + (2*k+3))%2 := by omega
  obtain ⟨f,g,h,i⟩ := low n _ a p opp e
  by_cases five : p = 5
  · subst p
    exact h₁ n k a ns gt hk good (f rfl) e
  have big : 5 < p := by omega
  have ok : 80 < a ∨ a ∈ ([7,11,13,17,19,27,29,31,32,43,47,73,79] : List ℕ) := by
    rcases bases n _ a p opp e pr big with large | small
    · exact .inl large
    right
    have one : a ≠ 1 := fun eq => ns ⟨1, by rw [eq]⟩
    have nine : a ≠ 9 := fun eq => ns ⟨3, by rw [eq]⟩
    simpa only [List.mem_cons, one, nine, false_or] using small
  rcases le_or_gt p 13 with hp' | hp'
  · exact h₂ n k a p pr big hp' ns gt hk good ok g h i e
  · exact h₃ n k a p pr hp' ns gt hk good ok e

end OMA.R_oeis_a113191_R1_H4_R1_H2_R2
