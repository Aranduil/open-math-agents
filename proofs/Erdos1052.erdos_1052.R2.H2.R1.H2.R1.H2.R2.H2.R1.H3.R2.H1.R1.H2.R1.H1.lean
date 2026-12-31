import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1_H3_R2_H1_R1_H2_R1
import Mathlib
-- Credit: @Zenzumai (Daniel Leivas, assisted by Codex)
-- The witnesses, binary Lucas certificates and prime-divisor argument below 853
-- are due to @bdolan02. See the following file for the original proof and prior work.
-- Source: @bdolan02, https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R3.lean
-- The 7, 13 and 19 obstructions and exists_prime_mod3 are from @adammcarter.
-- Source: @adammcarter, https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.lean
-- Earlier exclusions by @ayutaz and @thematthewdunlop-cpu, as cited by @bdolan02 (PR 53403).
-- uses note #211428
-- uses note #240162
-- We only need a short table for primes in (303,606] and three small obstructions
-- for composite exponents. The balance is impossible, so K = 0 suffices.

namespace FiveTail

theorem exists_prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hq := Nat.minFac_prime hN1
    have hqd := Nat.minFac_dvd N
    have h3 : N.minFac % 3 ≠ 0 := by
      intro h
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h).trans hqd
      omega
    by_cases h2 : N.minFac % 3 = 2
    · exact ⟨_, hq, hqd, h2⟩
    · have h1 : N.minFac % 3 = 1 := by omega
      obtain ⟨k, hk⟩ := hqd
      have hk2 : k % 3 = 2 := by
        have : (N.minFac * k) % 3 = 2 := by rw [← hk]; exact hN
        rw [Nat.mul_mod, h1] at this
        omega
      have hklt : k < N := by
        have := hq.two_le
        have hk0 : 0 < k := by omega
        calc k < N.minFac * k := by nlinarith
          _ = N := hk.symm
      obtain ⟨p, hp, hpd, hp2⟩ := ih k hklt hk2
      exact ⟨p, hp, hpd.trans (Dvd.intro_left _ hk.symm), hp2⟩


-- Binary Lucas checker from @AlfredMelson (PR 41447), following Menelik Baye and @futurum-dev.
set_option maxRecDepth 12000 in
private theorem prime_of_cert (p a : ℕ) (L : List ℕ) :
    let power := Nat.binaryRec (motive := fun _ => ℕ) (1 % p)
      (fun b _ t => (if b then a * (t * t) else t * t) % p)
    (decide (1 < p) && (p - 1 == L.prod) && (power (p - 1) == 1) &&
      L.all (fun q => power ((p - 1) / q) != 1)) = true →
    (∀ q ∈ L, q.Prime) → p.Prime := by
  intro power hc hL
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨hp, hprod⟩, hfull⟩, hall⟩ := hc
  have cast_power (n : ℕ) : (power n : ZMod p) = (a : ZMod p) ^ n := by
    induction n using Nat.binaryRec with
    | zero => simp [power, Nat.binaryRec_zero, ZMod.natCast_mod]
    | bit b n ih =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      change (((if b then a * (power n * power n) else power n * power n) % p : ℕ) : ZMod p) =
        (a : ZMod p) ^ (n.bit b)
      rw [ZMod.natCast_mod]
      cases b
      · simp [Nat.bit, two_mul, pow_add, ih]
      · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]
  have power_lt (n : ℕ) : power n < p := by
    induction n using Nat.binaryRec with
    | zero => exact Nat.mod_lt _ (by omega)
    | bit b n _ =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · simpa only [hfull, Nat.cast_one] using (cast_power (p - 1)).symm
  · intro q hq hqd h
    rw [hprod] at hqd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    have hqx' : q = x := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx
    subst hqx'
    have hcast : (power ((p - 1) / q) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [cast_power, h, Nat.cast_one]
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    exact hall q hx (by simpa only [Nat.mod_eq_of_lt (power_lt _), Nat.mod_eq_of_lt hp] using hmod)

set_option maxRecDepth 12000 in
private theorem prime_10473667 : Nat.Prime 10473667 := by
  apply prime_of_cert 10473667 3 [2, 3, 7, 17, 14669] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;>
    norm_num

set_option maxRecDepth 12000 in
private theorem prime_321801569 : Nat.Prime 321801569 := by
  apply prime_of_cert 321801569 3 [2, 2, 2, 2, 2, 11, 17, 53777] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

set_option maxRecDepth 12000 in
private theorem prime_1445366047 : Nat.Prime 1445366047 := by
  apply prime_of_cert 1445366047 3 [2, 3, 23, 10473667] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;>
    first | exact prime_10473667 | norm_num

set_option maxRecDepth 12000 in
private theorem prime_11735479157 : Nat.Prime 11735479157 := by
  apply prime_of_cert 11735479157 2 [2, 2, 50411, 58199] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;>
    norm_num

set_option maxRecDepth 12000 in
private theorem prime_2112386248261 : Nat.Prime 2112386248261 := by
  apply prime_of_cert 2112386248261 2 [2, 2, 3, 3, 5, 11735479157] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact prime_11735479157 | norm_num

set_option maxRecDepth 12000 in
private theorem prime_567508524694081 : Nat.Prime 567508524694081 := by
  apply prime_of_cert 567508524694081 7 [2, 2, 2, 2, 2, 2, 3, 5, 409, 1445366047] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact prime_1445366047 | norm_num

set_option maxRecDepth 12000 in
private theorem prime_19858777672439210774563927 : Nat.Prime 19858777672439210774563927 := by
  apply prime_of_cert 19858777672439210774563927 3 [2, 3, 3, 3, 541, 321801569, 2112386248261] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact prime_321801569 | exact prime_2112386248261 | norm_num


private def directRows : List (ℕ × ℕ) := [
  (307, 1229),
  (313, 90107330782710173585723984396630473536745919968792358417711960610369521),
  (331, 48989),
  (337, 99347042703101),
  (349, 8942070323),
  (367, 73219364069),
  (373, 11154375543111756821332089996502714524028241938815715700967871500680683519826453861993140068830879201),
  (379, 37850067509),
  (397, 37372787),
  (421, 205114040909),
  (433, 137082542813711740361),
  (439, 662755721911092119744737643749343823193619423487281),
  (457, 117220108378126490381762151218816684092066444528511689043053528260965023351980155831635995424109),
  (463, 64249516403),
  (487, 661750709145526762982572000157367120136361),
  (499, 1783427),
  (523, 2438031578522051897525216049164414381),
  (547, 4544685586647174925709),
  (571, 673781),
  (577, 420694163),
  (601, 229583)]

private theorem direct_valid {d w : ℕ} (row : (d, w) ∈ directRows) :
    w % 6 = 5 ∧ w % 5 ≠ 0 ∧ w ∣ 1 + (5 : ℕ)^d := by
  have allRows : directRows.all (fun row =>
      decide (row.2 % 6 = 5 ∧ row.2 % 5 ≠ 0 ∧ row.2 ∣ 1 + (5 : ℕ)^row.1)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp allRows (d, w) row)


set_option maxRecDepth 10000 in
set_option maxHeartbeats 1400000 in
private theorem cover : ∀ i : Fin 607, 303 < i.val → i.val % 6 = 1 →
    ¬ 5 ∣ i.val → ¬ 11 ∣ i.val → ¬ 17 ∣ i.val → ¬ 23 ∣ i.val →
    7 ∣ i.val ∨ 13 ∣ i.val ∨ 19 ∣ i.val ∨
    i.val ∈ directRows.map Prod.fst ∨ i.val = 409 ∨ i.val = 541 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1400000 in
theorem impossible {a e : ℕ} {S : Finset ℕ}
    (lo : 303 < e) (hi : e ≤ 606) (oe : Odd e) (res : ∀ d, d ∣ e → d%6=1)
    (sp : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 5) (sm : ∀ p ∈ S, p % 3 ≠ 2)
    (bal : (1+2^a)*(1+5^e)*(∏ p ∈ S, (1+p)) = 2^(a+1)*5^e*∏ p ∈ S, p) : False := by
  have into {p : ℕ} (pr : p.Prime) (n2 : p ≠ 2) (n5 : p ≠ 5)
      (hp : p ∣ (1+2^a)*(1+5^e)*(∏ q ∈ S, (1+q))) : p ∈ S := by
    rw [bal] at hp
    rcases pr.dvd_mul.mp hp with h|h
    · rcases pr.dvd_mul.mp h with u|u
      · exact False.elim (n2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow u)))
      · exact False.elim (n5 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_five).mp (pr.dvd_of_dvd_pow u)))
    obtain ⟨q,hq,dv⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq pr (sp q hq).1).mp dv]
  have seed {p : ℕ} (pr : p.Prime) (n2 : p ≠ 2) (n5 : p ≠ 5) (h : p ∣ 1+5^e) : p ∈ S :=
    into pr n2 n5 ((h.mul_left _).mul_right _)
  have step {p q : ℕ} (hp : p ∈ S) (qr : q.Prime) (n2 : q ≠ 2) (n5 : q ≠ 5)
      (h : q ∣ 1+p) : q ∈ S :=
    into qr n2 n5 (dvd_mul_of_dvd_right (h.trans (Finset.dvd_prod_of_mem (fun r : ℕ => 1+r) hp)) _)
  have lift {d : ℕ} (dv : d ∣ e) : 1 + 5^d ∣ 1 + (5 : ℕ)^e := by
    obtain ⟨t,eq⟩ := dv
    have ot : Odd t := Odd.of_dvd_nat oe (by rw [eq]; exact dvd_mul_left _ _)
    rw [eq, pow_mul]
    simpa only [one_pow] using ot.nat_add_dvd_pow_add_pow 1 (5^d)
  have cv := cover ⟨e,by omega⟩ lo (res e (dvd_refl _))
    (fun h => by have := res 5 h; omega) (fun h => by have := res 11 h; omega)
    (fun h => by have := res 17 h; omega) (fun h => by have := res 23 h; omega)
  change 7 ∣ e ∨ 13 ∣ e ∨ 19 ∣ e ∨ e ∈ directRows.map Prod.fst ∨ e = 409 ∨ e = 541 at cv
  rcases cv with h|h|h|h|rfl|rfl
  · have u := seed (p:=29) (by decide) (by decide) (by decide)
      ((by decide : 29 ∣ 1+(5:ℕ)^7).trans (lift h))
    exact sm 29 u (by decide)
  · have u := seed (p:=5227) (by norm_num) (by decide) (by decide)
      ((by decide : 5227 ∣ 1+(5:ℕ)^13).trans (lift h))
    exact sm 1307 (step u (by norm_num) (by decide) (by decide) (by decide)) (by decide)
  · have u := seed (p:=761) (by norm_num) (by decide) (by decide)
      ((by decide : 761 ∣ 1+(5:ℕ)^19).trans (lift h))
    exact sm 761 u (by decide)
  · obtain ⟨⟨t,w⟩,row,eq⟩ := List.mem_map.mp h
    change t=e at eq
    subst t
    obtain ⟨hw,hw5,hit⟩ := direct_valid row
    obtain ⟨q,qr,qd,qm⟩ := exists_prime_mod3 w (by omega)
    exact sm q (seed qr (by intro hq; subst q; omega) (by intro hq; subst q; omega) (qd.trans hit)) qm
  · have u := seed prime_567508524694081 (by decide) (by decide) (by decide +kernel)
    exact sm 41 (step u (by decide) (by decide) (by decide) (by decide)) (by decide)
  · have u := seed prime_19858777672439210774563927 (by decide) (by decide) (by decide +kernel)
    exact sm 83 (step u (by decide) (by decide) (by decide) (by decide)) (by decide)
end FiveTail

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1_H3_R2_H1_R1_H2_R1.H1 := by
  intro e lo hi oe res
  refine ⟨0, ?_⟩
  intro a S _ _ _ sp sm bal
  exact False.elim (FiveTail.impossible lo hi oe res sp sm bal)

