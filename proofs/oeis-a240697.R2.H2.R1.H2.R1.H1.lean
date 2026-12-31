import OMAReductions.R_oeis_a240697_R2_H2_R1_H2_R1

/-!
A fixed gap works throughout this block, even at the multiples of 3:
each index except 2729 admits gap six. At 2729 the minimum is twelve.
For indices prime to 3, the only way a smaller positive gap can occur
is to start with 3. This also gives an exact formula for the minimum
using at most three primality tests whenever gap six is available.
-/

namespace SixGap
open OMA.S_oeis_a240697 OMA.R_oeis_a240697_R2

private abbrev pair (n p d : ℕ) : Prop :=
  (p + d ≤ n) ∧ p.Prime ∧ (p+d).Prime ∧
    (2*n-(p+d)).Prime ∧ (2*n-p).Prime

private lemma build {n p d : ℕ} (hd : 0 < d) (h : pair n p d) : IsGap n d := by
  obtain ⟨le,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨p,p+d,2*n-(p+d),2*n-p,h₁,h₂,h₃,h₄,
    by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma avoid {p : ℕ} (hp : p.Prime) (h : 3 < p) : ¬ 3 ∣ p := by
  intro hd
  have := (Nat.dvd_prime hp).mp hd
  omega

-- Both summands must be congruent to n modulo 3.
private lemma same {n p q : ℕ} (hn : ¬ 3 ∣ n) (hp : ¬ 3 ∣ p) (hq : ¬ 3 ∣ q)
    (h : p+q = 2*n) : p % 3 = n % 3 := by
  have hh := congrArg (fun x : ℕ => x % 3) h
  change (p+q)%3 = (2*n)%3 at hh
  rw [Nat.add_mod, Nat.mul_mod] at hh
  have e₁ : p % 3 = 1 ∨ p % 3 = 2 := by omega
  have e₂ : q % 3 = 1 ∨ q % 3 = 2 := by omega
  have e₃ : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases e₁ with h₁|h₁ <;> rcases e₂ with h₂|h₂ <;> rcases e₃ with h₃|h₃ <;>
    rw [h₁,h₂,h₃] at hh <;> first | exact h₁.trans h₃.symm | contradiction

theorem shape {n d : ℕ} (hn : ¬ 3 ∣ n) (h : IsGap n d) :
    6 ∣ d ∨ pair n 3 d := by
  have even := two_dvd_of_isGap h
  obtain ⟨p,q,r,s,hp,hq,hr,hs,u,v,w,a,b,c⟩ := h
  have h₂ := hp.two_le
  have odd : ¬ 2 ∣ s := by
    intro hd
    have := (Nat.dvd_prime hs).mp hd
    omega
  have lo : 3 ≤ p := by omega
  by_cases he : p = 3
  · right
    rw [pair,show 3+d = q by omega,show 2*n-q = r by omega,show 2*n-3 = s by omega]
    exact ⟨by omega, Nat.prime_three, hq, hr, hs⟩
  · left
    have e₁ := same hn (avoid hp (by omega)) (avoid hs (by omega)) a
    have e₂ := same hn (avoid hq (by omega)) (avoid hr (by omega)) b
    omega

/-- An exact test once gap six exists. -/
theorem formula {n : ℕ} (lo : 7 ≤ n) (hn : ¬ 3 ∣ n) (h : IsGap n 6) :
    a n = if (2*n-3).Prime ∧ (2*n-5).Prime then 2
          else if (2*n-3).Prime ∧ (2*n-7).Prime then 4 else 6 := by
  have hmem : IsGap n (a n) := Nat.sInf_mem (s := {d : ℕ | IsGap n d}) ⟨6,h⟩
  have possible := key (Or.inr (Or.inr rfl)) h
  have test {d : ℕ} (hd : d = 2 ∨ d = 4) (eq : a n = d) :
      (2*n-3).Prime ∧ (2*n-(3+d)).Prime := by
    rw [eq] at hmem
    obtain div | hh := shape hn hmem
    · omega
    · exact ⟨hh.2.2.2.2,hh.2.2.2.1⟩
  split
  · rename_i ht
    have u : IsGap n 2 := build (p := 3) (by decide)
      ⟨by omega, Nat.prime_three, by decide, ht.2, ht.1⟩
    have : a n ≤ 2 := Nat.sInf_le u
    omega
  · rename_i nt
    have ne₂ : a n ≠ 2 := fun e => nt (test (Or.inl rfl) e)
    split
    · rename_i ht
      have u : IsGap n 4 := build (p := 3) (by decide)
        ⟨by omega, Nat.prime_three, by decide, ht.2, ht.1⟩
      have : a n ≤ 4 := Nat.sInf_le u
      omega
    · rename_i nv
      have ne₄ : a n ≠ 4 := fun e => nv (test (Or.inr rfl) e)
      omega

-- Between b and b² one gcd tests all possible small prime factors.
private lemma window {b n : ℕ} (hb : 1 ≤ b) (lo : b < n) (hi : n ≤ b*b) :
    n.gcd b.factorial = 1 ↔ n.Prime := by
  constructor
  · intro h
    by_contra hn
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hn
    rw [sq] at hsq
    have hle : n.minFac ≤ b := by
      by_contra! big
      exact (Nat.not_lt_of_ge (hsq.trans hi)) (Nat.mul_self_lt_mul_self big)
    have hp := Nat.minFac_prime (show n ≠ 1 by omega)
    have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_factorial hp.pos hle)
    rw [h] at hd
    exact hp.not_dvd_one hd
  · intro hp
    exact hp.coprime_iff_not_dvd.mpr (fun h => lo.not_ge (hp.dvd_factorial.mp h))

private def test (n : ℕ) : Bool :=
  if n ≤ 100 then decide n.Prime else decide (n.gcd (Nat.factorial 100) = 1)

private lemma test_iff {n : ℕ} (h : n ≤ 10000) : test n = true ↔ n.Prime := by
  unfold test
  split
  · exact decide_eq_true_iff
  · rw [decide_eq_true_eq]
    exact window (b := 100) (by decide) (by omega) h

private abbrev check (n p d : ℕ) : Prop :=
  p+d ≤ n ∧ test p = true ∧ test (p+d) = true ∧
    test (2*n-(p+d)) = true ∧ test (2*n-p) = true

private lemma check_iff {n p d : ℕ} (hi : n ≤ 4000) :
    check n p d ↔ pair n p d := by
  by_cases h : p+d ≤ n
  · unfold check pair
    rw [test_iff (n := p) (by omega),test_iff (n := p+d) (by omega),
      test_iff (n := 2*n-(p+d)) (by omega),test_iff (n := 2*n-p) (by omega)]
  · simp [check,pair,h]

-- Base 4096, with the low twelve bits belonging to n = 2001.
private def table : ℕ :=
  0x431370a703d0e905323b03506506702feb106102917f02503d05301f05303510f01702f04901102900d00b16100700503503d0350178e902f01160700d00b02500700501f3ad01701f01701152900d00b00d00700500700503500700502f0970df02950b02502906701f13706101f0171b137101109d00d00b0970070050490070050430650ad03d0830a723b0350e34cf02f1014630290fb02506b10701f06510103d0170838530110bf00d00b1370070050ad02510f06b01f06706503d0171014090110bf00d00b05300700535902504908301f0430834090170fb36d01103500d00b02f00700502910f02506535501f0831b10970171c90fb01143f00d00b4cf0070051b103d0651b103d0350df09702f50b067029a6f02502960701f08317501f0170c103d01125f00d00b25900700517500700516f02503516f01f02f09d1610170970250112dd00d00b2d700700513303d01114b00d00b21d0070053370070051330251f706701f10706135501721d10701133700d00b11500700504901f0e904310701703d0df0116f700d00b0df0070052ef0291070250e910101f0c10bf0df0171370c101123300d00b0ad0070050a73df0ad4430c109d4430c109717f09d10f2330970ad1076cd0a708369d0a70fb09d0831070973ad0ad09728d06b3df06706567f0615510670650e90613cb05316f0df13714b0490830670430bf04903d1bb04313703503d05302f14b03502904902513704301f0ad02509701701f03501110f00d00b1b100700500d00b0e900700503501f01702f10f01102900d00b0650070051610070050176f10670113df00d00b17500700516f0430530c103d0a725f04903525904302f58f03d0291c90250350c101f02f09d1bb0170970250111b100d00b1330070052ef08301109d00d00b0970070051b10c108311506b0530670650e306104906b4cf04306517503d06516f06103504906502f0430c102903d0250bf0df01f08316f02f01704902901102500d00b01f0070050c101702913301116100d00b01700700501101f00d00b26500700509d00700500d00b06b00700503521d06102f60706102911502505310f01f05316f04901723b04301106700d00b06100700516f25902f21d05302914b02502904901f44304301f01703d13701113300d00b2590070050c100700502501f1f701f21d01711501701110f00d00b00d0070050070050ad0970fb0a710f1bb0fb21d06b3b30670653350610e30e90df3ad0e316f05308323b06b1cd0490651cd04315b1bb03d0bf06b45d03506514b02f3ad0490293710250a705301f1370a709d0171cd0970111cd00d00b5c900700503501f08302f09701702910f01128100d00b33500700501706706501106100d00b4cf0070056070533ad06706505304914b17f04304913703d04313742703513704902f03504302902f0250e902901f0253b30df0173710df01101700d00b01100700500b0970070050c10110fb00d00b0e90070050e31150ad0bf10f0a70e33550a733509d06b0ad0670650a70610c10bf09709d0bf1b10530bf1b10830ad0490830a70430df08303d06b0a706703533506102f91d06102906b02505306501f05308304901708304301105300d00b06b00700506503d02f0652dd02906502502903501f02902f01f01702901f01108300d00b37100700501700700501100700500b09700700526501102900d00b01700700501104300d00b03d00700558f00700536d00700506702902f0250e902901f0250290df0171370df01101700d00b01100700500b03d0070050c10070050c102f64d1b10290350250ad02f01f0a70293370170fb09d01117f00d00b01700700501123b00d00b58f0070051c908316109d14b15b0971bb17f14b06b0830670650bf0610655d506113710713305306b14b0530650490612810430655d503d09705303d0350e310f02f10117502908302502910701f0fb03501f01702f10f01102900d00b0650070050e900700501701f0df01121d00d00b17500700500d00b28d0070050e92590c10352590df02f1750ad0291150250ad0c101f0a709d1070170970670111b100d00b13300700514b08305309d0e908309704906b0df0430650df03d23306706503506106702f3df0610290c10250830c101f05304903d01704304901103d00d00b0df00700509d02503504901f02f0250e901701f0250110c100d00b0df00700500d00b01100700500b01f0070050670170290610111bb00d00b0170070050114cf00d00b04900700504300700503d0971f703d03505309702f13706702908302502917f01f03d17f01f01703514b01102f00d00b02900700516100700510706103501750b02f01104900d00b02500700501f03d0e903d01703503d01102f00d00b02900700517f01f01f17f01f01701701f01101100d00b00b0070050050070050ad0070050a721d0530a704909d08304306b0e903d0650e303d0350e39f702f06b0c102906502502925101f2811bb01f01705303d01106500d00b0650070050ad0070050530251bb03501f04902f0670170290610110e900d00b03500700501723b05301104900d00b04300700503d01f01703d03501103d00d00b04900700502500700501f02905301f01705301f0110e300d00b03b00700503500700502f00700502914b01102900d00b02900700501700700501113300d00b2ef00700526500700511500700509d09705309704906510f0433d117503d08316f03d03516f0fb02f2ef0490292ef0250290df01f06506701f01706137101114b00d00b2ef0070050c100700504904301704303d01103d00d00b14b00700517502f02909d02510702501f10101f1070170970170112dd00d00b00d0070050070050531150df10110f0490fb06704308306103d23306106503506105302f21d05302904902506504301f0ad03d5c901703d03501103d00d00b17500700502502916101f0290ad01f01703501f01102f00d00b0290070051bb00700506b00700501709706101106700d00b0610070050610831bb23b04906b7db04306504903d08304306b03503d06502f03d0350292590250656f701f06502502901701f09701101f00d00b03d00700500d00b08300700516100700501702505301101f00d00b0490070050430110ad00d00b01700700501152900d00b0df00700502500700501f03d10110f01703510f01102f00d00b0290070050e913301f06b13306701714b06101106700d00b06100700509713705310f0490bf10f04328704903d1cd04303d03503d0bf02f11503502910f02502906701f33502501f01701f0fb01109700d00b09700700500d0070050070051f703d08306b10f03506514b02f08326502913702506505301f06506b06101706509701106500d00b33500700503504308302f03d04902903d0250bf0c101f0fb06702901702502901101f00d00b01f00700558f0111cd00d00b01700700501100700500b03d0070055cb0070054090291610250290ad01f17506b01f0170650670113ad00d00b16100700505300700513701f0490830490170830430111bb00d00b03500700502f21d02f02933702506502501f10701f06501701f0170113df00d00b00d0070050070050e90070050350430df02f03d15b02940902502935501f0e914b01f0170250c101101f00d00b17500700506700700500d00b0a70070050352ef05302f4630970290490250ad04301f0a703d1070174cf03501169d00d00b13300700502537106b01f06706514b0170a70df0111cd00d00b05300700506b13304906514b04315b0c103d08325f14b03525913702f11504902910f02506b0df01f06509d0610170970fb01111500d00b10f0070050c101f3351b10430170df03d01121d00d00b23b0070050670650290610250ad09701f06b25905301721d06101104900d00b04300700503d0bf05309d03508309702f0bf0670290bf02503d03501f08302f09d01702909701102900d00b0fb00700501703d06501106100d00b25900700533700700502506b03501f06502f04301702903d01106500d00b06500700501704902901102500d00b01f0070052650171370df01103500d00b02f00700502901f0250292dd0170290c101101700d00b01100700500b14b00700535500700511500700509d137053097049

private def start (n : ℕ) : ℕ := (table >>> (12*(n-2001))) % 4096
private def size (n : ℕ) : ℕ := if n = 2729 then 12 else 6

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem cert {n : ℕ} (lo : 2000 < n) (hi : n ≤ 4000) : IsGap n (size n) := by
  have tab : ∀ i : Fin 20, ∀ j : Fin 100,
      let k := 2001+i.val*100+j.val
      check k (start k) (size k) := by
    intro i
    fin_cases i <;> decide +kernel
  have h := tab ⟨(n-2001)/100, by omega⟩ ⟨(n-2001)%100, by omega⟩
  dsimp only at h
  rw [show 2001+(n-2001)/100*100+(n-2001)%100 = n by omega] at h
  exact build (by unfold size; split <;> decide) ((check_iff hi).mp h)

theorem six {n : ℕ} (lo : 2000 < n) (hi : n ≤ 4000) (hne : n ≠ 2729) :
    IsGap n 6 := by
  simpa only [size,if_neg hne] using cert lo hi

-- No other gap below twelve works at the exceptional index.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem noSix : ¬ IsGap 2729 6 := by
  have tab : ∀ i : Fin 21, ∀ j : Fin 130, ¬ check 2729 (130*i.val+j.val) 6 := by
    intro i
    fin_cases i <;> decide +kernel
  rintro ⟨p,q,r,s,hp,hq,hr,hs,u,v,w,a,b,c⟩
  have h := tab ⟨p/130, by omega⟩ ⟨p%130, by omega⟩
  dsimp only at h
  rw [show 130*(p/130)+p%130 = p by omega] at h
  apply h
  apply (check_iff (by decide : 2729 ≤ 4000)).mpr
  rw [pair,show p+6 = q by omega,show 2*2729-q = r by omega, show 2*2729-p = s by omega]
  exact ⟨by omega,hp,hq,hr,hs⟩

theorem exception : a 2729 = 12 := by
  have w : IsGap 2729 12 := cert (n := 2729) (by decide) (by decide)
  have mem : IsGap 2729 (a 2729) := Nat.sInf_mem (s := {d : ℕ | IsGap 2729 d}) ⟨12,w⟩
  have le : a 2729 ≤ 12 := Nat.sInf_le w
  have ne : a 2729 ≠ 6 := fun e => noSix (e ▸ mem)
  have pos : 0 < a 2729 := by
    obtain ⟨p,q,r,s,_,_,_,_,h,_,_,_,_,h'⟩ := mem
    omega
  obtain div | h := shape (by decide : ¬ 3 ∣ 2729) mem
  · omega
  · have hd : 5 ∣ 2*2729-3 := ⟨1091, by decide⟩
    have := (Nat.dvd_prime h.2.2.2.2).mp hd
    omega

theorem block {n : ℕ} (lo : 2000 < n) (hi : n ≤ 4000) (hne : n ≠ 2729) :
    a n = 2 ∨ a n = 4 ∨ a n = 6 :=
  key (Or.inr (Or.inr rfl)) (six lo hi hne)

end SixGap

theorem OMA.solution : OMA.R_oeis_a240697_R2_H2_R1_H2_R1.H1 := by
  intro n lo hi _ hn
  apply SixGap.block lo hi
  rintro rfl
  exact hn (by decide +kernel)
