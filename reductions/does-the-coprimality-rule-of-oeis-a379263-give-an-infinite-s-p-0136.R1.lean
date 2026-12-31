import OMAStatements.S_does_the_coprimality_rule_of_oeis_a379263_give_an_infinite_s_p_0136

-- Reduction does-the-coprimality-rule-of-oeis-a379263-give-an-infinite-s-p-0136.R1 of Does the coprimality rule of OEIS A379263 give an infinite sequence from some start?
-- Credit: @PythonProgrammer77
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_does_the_coprimality_rule_of_oeis_a379263_give_an_infinite_s_p_0136_R1

open OMA.S_does_the_coprimality_rule_of_oeis_a379263_give_an_infinite_s_p_0136

-- Certify the seed and its first 920 greedy choices. A bit set represents
-- the values already used. The second test checks every smaller candidate.
lemma mask_iff (f : ℕ → ℕ) (n k : ℕ) :
    (Nat.rec (motive := fun _ => ℕ) 0 (fun i b => b ||| (2 : ℕ)^(f i)) n).testBit k = true ↔
      ∃ i < n, f i = k := by
  induction n with
  | zero => simp
  | succ n ih =>
    change ((Nat.rec (motive := fun _ => ℕ) 0 (fun i b => b ||| (2 : ℕ)^(f i)) n |||
      (2 : ℕ)^(f n)).testBit k = true) ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro (⟨i,hi,he⟩ | he)
      · exact ⟨i,by omega,he⟩
      · exact ⟨n,by omega,he⟩
    · rintro ⟨i,hi,he⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
      · exact Or.inl ⟨i,hlt,he⟩
      · exact Or.inr he

lemma all_below (p : ℕ → Bool) (n : ℕ)
    (h : Nat.rec (motive := fun _ => Bool) true (fun k b => p k && b) n = true) :
    ∀ k < n, p k = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    change (p n && _) = true at h
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    intro k hk
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
    · exact ih hb k hlt
    · exact ha

lemma checked_step (f : ℕ → ℕ) (n : ℕ)
    (h :
      let x := f n
      let u := f (n+1) * f (n+2)
      let v := f (n+3)
      let mask := Nat.rec (motive := fun _ => ℕ) 0 (fun i b => b ||| (2 : ℕ)^(f i)) (n+3)
      ((0 < v && !mask.testBit v && Nat.gcd v x == 1 && 1 < Nat.gcd v u) &&
        Nat.rec (motive := fun _ => Bool) true (fun k b =>
          (k == 0 || mask.testBit k || !(Nat.gcd k x == 1) || !(1 < Nat.gcd k u)) && b) v)
        = true) :
    IsLeast (admissible f n) (f (n+3)) := by
  let mask := Nat.rec (motive := fun _ => ℕ) 0 (fun i b => b ||| (2 : ℕ)^(f i)) (n+3)
  let u := f (n+1) * f (n+2)
  let p := fun k : ℕ =>
    (k == 0 || mask.testBit k || !(Nat.gcd k (f n) == 1) || !(1 < Nat.gcd k u))
  obtain ⟨hc,hlt⟩ := Bool.and_eq_true_iff.mp h
  have hs := all_below p (f (n+3)) hlt
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at hc
  obtain ⟨⟨⟨hp,hu⟩,hg⟩,hd⟩ := hc
  constructor
  · refine ⟨hp,?_,hg,hd⟩
    intro i hi he
    have ht := (mask_iff f (n+3) (f (n+3))).mpr ⟨i,by omega,he⟩
    exact Bool.false_ne_true (hu.symm.trans ht)
  · intro k hk
    obtain ⟨hp',hu',hg',hd'⟩ := hk
    by_contra! ht
    have hu : mask.testBit k ≠ true := by
      intro he
      obtain ⟨i,hi,hf⟩ := (mask_iff f (n+3) k).mp he
      exact hu' i (by omega) hf
    have hv := hs k ht
    simp [p, u, ne_of_gt hp',hu,hg',hd'] at hv

lemma check_part (p : ℕ → Bool) (s l : ℕ) (h : (List.range' s l).all p = true)
    (i : ℕ) (lo : s ≤ i) (hi : i < s+l) : p i = true := by
  apply List.all_eq_true.mp h
  rw [List.mem_range']
  exact ⟨i-s,by omega,by simp;omega⟩


-- Value at index i occupies bits 13*i through 13*i+12 of the following integer.
set_option maxRecDepth 32000 in
set_option maxHeartbeats 4800000 in
lemma opening : ∃ f : ℕ → ℕ, f 0 = 27 ∧ f 1 = 62 ∧ f 2 = 45 ∧
    (∀ n < 920, IsLeast (admissible f n) (f (n+3))) ∧
    2 ∣ f 920 ∧ ¬ 2 ∣ f 921 ∧ 2 ∣ f 922 := by
  let f := fun i : ℕ => ((121366582350539929622621685284555232251623987003272842863218764481450702835565126055532601895224378103409123268295471713285137923623250919760182581960545110014837467490291637831914387858188166943868407883329179142963891257532994566805220772067109502858058339891144406637035950688331012198308681553955675243550805083860277712888631889015764051281167167156916640171254729427460223247989023217862768516277120228743624101235523415224123859440451209903095995320754905441146339378031816367974749669306923486217244257086381580451342995560001961503085819548363155927871764616796965382794792088470617949002820508173413146763669242088804242531876096525914708418100654677850686454884215114221302970688498918855343530182004786298987249994313686494366535721359520191190494625268778473972983482678283738404000535602637135484852637498660519939872437959188214953867607258294614007419423535260982990454402742952306164114116115106500116326439444099262220022072161613241594048010764926688604657368120983752591850233427160382773602949880318957998093999703615860345776810411703422242381535225461220202353331849289477941257191226584943881301414285760008849736898992151872772535394730152154453832506339046463927819486926367817863311142887908697767504738070695677285369375566059153265277469098231040143849837083396539328625133932650383552562865450956354462941182510397471070812325940964527647797130695157568435117463602288899890032449194670212701906431398312586487600306503477544317294318160144440052352264465017559041425763271855443748316293586857716343427167938163788810474130474939772326452572584037923016316670902821154695566545014449611809989659074856840638525415896138338020919217276204719617474174672670326549931405526506566956363818767347395298112483667149417917950825263663547988675276885771811245191013967941906522929693376352900453278247686899806811987219225115979294422923034383706586153636508635051302149721455761498052267420132876399220160470190859525342474238019822631060120744354134601940875569718618591789769913337763314904697108887493040429715836126868808391811186928623163732076111375819706592743223152686955845850935970726525775561146403533638328343124064904453801899923426584315510231818659965121936297805180502557484982237185135835604540787592111559164498481245820293297332198358419906004558796097748857380501375880792652848232408277866334217987024898222487727010057663442821464064389779916566349797695374532683266045432392355904495013937925275544183904836110389424249293657969925438537180763080880813537899343669834923831379154032105904205228416587034396594761371459825826020803615354085802570761719787347707309382671264849851783071646664988169201261702685265761252257851165369843674865414937897204097515616242555629437219496638417444214486590424790006853036416813383793619298714485970649327617212929482791165480713266808396728711286220723275315616759765100698364560054360321175597279650333567309376265594068504964177026077042396324520774211122214333953775913477593001505313979972578492840732939405749314152790168172282348147490677270796357866206800509767349630568130742638987539656378669278893859561476233943978518020442450265827745918039793058272652088664376897942501847892887222679287451798308037920281845425429703511571222125652918857398897790163523105066840948081628327163995597224885031601959591803442131242417501658553430739339691028348068804224288768722109475079026476720644375228259204790098039309573479129721040998795728577281223416660431325246202063070753778031696772779831787698830296297207426866387540922274846723487609043633091532609421110233225697803729331589152835572514517212392914957325740523547 : ℕ) >>> (13*i)) % 8192
  let test := fun n : ℕ =>
    let x := f n
    let u := f (n+1) * f (n+2)
    let v := f (n+3)
    let mask := Nat.rec (motive := fun _ => ℕ) 0 (fun i b => b ||| (2 : ℕ)^(f i)) (n+3)
    (0 < v && !mask.testBit v && Nat.gcd v x == 1 && 1 < Nat.gcd v u) &&
    Nat.rec (motive := fun _ => Bool) true (fun k b =>
      (k == 0 || mask.testBit k || !(Nat.gcd k x == 1) || !(1 < Nat.gcd k u)) && b) v

  refine ⟨f,by decide +kernel,by decide +kernel,by decide +kernel,?_,
    by decide +kernel,by decide +kernel,by decide +kernel⟩
  intro i hi
  apply checked_step
  change test i = true
  have h0 : (List.range' 0 240).all test = true := by
    dsimp only [test, f]
    as_aux_lemma => decide +kernel
  by_cases h : i < 240
  · exact check_part test 0 240 h0 i (by omega) (by omega)
  have h240 : (List.range' 240 120).all test = true := by
    dsimp only [test, f]
    as_aux_lemma => decide +kernel
  by_cases h : i < 360
  · exact check_part test 240 120 h240 i (by omega) (by omega)
  have h360 : (List.range' 360 100).all test = true := by
    dsimp only [test, f]
    as_aux_lemma => decide +kernel
  by_cases h : i < 460
  · exact check_part test 360 100 h360 i (by omega) (by omega)
  have h460 : (List.range' 460 80).all test = true := by
    dsimp only [test, f]
    as_aux_lemma => decide +kernel
  by_cases h : i < 540
  · exact check_part test 460 80 h460 i (by omega) (by omega)
  have h540 : (List.range' 540 80).all test = true := by
    dsimp only [test, f]
    as_aux_lemma => decide +kernel
  by_cases h : i < 620
  · exact check_part test 540 80 h540 i (by omega) (by omega)
  have h620 : (List.range' 620 70).all test = true := by
    dsimp only [test, f]
    as_aux_lemma => decide +kernel
  by_cases h : i < 690
  · exact check_part test 620 70 h620 i (by omega) (by omega)
  have h690 : (List.range' 690 60).all test = true := by
    dsimp only [test, f]
    as_aux_lemma => decide +kernel
  by_cases h : i < 750
  · exact check_part test 690 60 h690 i (by omega) (by omega)
  have h750 : (List.range' 750 60).all test = true := by
    dsimp only [test, f]
    as_aux_lemma => decide +kernel
  by_cases h : i < 810
  · exact check_part test 750 60 h750 i (by omega) (by omega)
  have h810 : (List.range' 810 55).all test = true := by
    dsimp only [test, f]
    as_aux_lemma => decide +kernel
  by_cases h : i < 865
  · exact check_part test 810 55 h810 i (by omega) (by omega)
  have h865 : (List.range' 865 55).all test = true := by
    dsimp only [test, f]
    as_aux_lemma => decide +kernel
  exact check_part test 865 55 h865 i (by omega) (by omega)

-- Odd, even, odd. Every odd legal candidate loses to a smaller unused
-- even number coprime to the blocker. Existence of a candidate is automatic.
def H1 : Prop :=
  ∀ (a : ℕ → ℕ) (n : ℕ), 920 ≤ n → a 0 = 27 → a 1 = 62 → a 2 = 45 →
    (∀ j < n, IsLeast (admissible a j) (a (j+3))) →
    ¬ 2 ∣ a n → 2 ∣ a (n+1) → ¬ 2 ∣ a (n+2) →
    ∀ m ∈ admissible a n, ¬ 2 ∣ m →
      ∃ k : ℕ, 0 < k ∧ 2*k < m ∧ Nat.Coprime k (a n) ∧
        ∀ i ≤ n+2, a i ≠ 2*k

-- Even, odd, even. Only the case of a middle term whose prime factors
-- are all blocked needs attention. The last term must then have a new
-- prime factor relative to the blocker.
def H2 : Prop :=
  ∀ (a : ℕ → ℕ) (n : ℕ), 920 ≤ n → a 0 = 27 → a 1 = 62 → a 2 = 45 →
    (∀ j < n, IsLeast (admissible a j) (a (j+3))) →
    2 ∣ a n → ¬ 2 ∣ a (n+1) → 2 ∣ a (n+2) →
    (∀ p : ℕ, p.Prime → p ∣ a (n+1) → p ∣ a n) →
    ∃ p : ℕ, p.Prime ∧ p ∣ a (n+2) ∧ ¬ p ∣ a n

lemma depends_on_prefix {f g : ℕ → ℕ} (n : ℕ)
    (h : ∀ i ≤ n+2, f i = g i) : admissible f n = admissible g n := by
  ext m
  simp only [admissible, Set.mem_ofPred_eq, h n (by omega), h (n+1) (by omega), h (n+2) le_rfl]
  have hu : (∀ i ≤ n+2, f i ≠ m) ↔ (∀ i ≤ n+2, g i ≠ m) := by
    constructor <;> intro ha i hi
    · rw [← h i hi]
      exact ha i hi
    · rw [h i hi]
      exact ha i hi
  rw [hu]

-- Use a total recursion even on histories with no continuation. The
-- separate induction below proves that the candidate set is never empty.
lemma trajectory (f : ℕ → ℕ) :
    ∃ a : ℕ → ℕ, (∀ i < 923, a i = f i) ∧
      ∀ n ≥ 920, a (n+3) = sInf (admissible a n) := by
  classical
  let step (t : ℕ) (g : ∀ i, i < t → ℕ) :=
    if t < 923 then f t else
      sInf (admissible (fun i => if h : i < t then g i h else 0) (t-3))
  let a := fun i => Nat.strongRecOn (motive := fun _ => ℕ) i step
  have eqn (i : ℕ) : a i = step i (fun j _ => a j) := Nat.strongRecOn_eq step i
  refine ⟨a,fun i hi => ?_,fun n hn => ?_⟩
  · rw [eqn]
    simp only [step, if_pos hi]
  · rw [eqn (n+3)]
    simp only [step, if_neg (by omega : ¬n+3 < 923), Nat.add_sub_cancel]
    apply congrArg sInf
    apply depends_on_prefix
    intro i hi
    simp [show i < n+3 by omega]

lemma unused_power {a : ℕ → ℕ} {n p : ℕ} (hp : p.Prime)
    (hs : ¬p ∣ a n) (hd : p ∣ a (n+1)*a (n+2)) :
    (admissible a n).Nonempty := by
  let M := (Finset.range (n+3)).sup a
  refine ⟨p^(M+1), pow_pos hp.pos _, ?_,
    ((hp.coprime_iff_not_dvd.mpr hs).pow_left _).gcd_eq_one, ?_⟩
  · intro i hi
    have hm : a i ≤ M := Finset.le_sup (f := a) (Finset.mem_range.mpr (by omega))
    have hlt : M+1 < p^(M+1) := lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_left hp.two_le _)
    exact ne_of_lt (by omega)
  · exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (pow_pos hp.pos _))
      (Nat.dvd_gcd (dvd_pow_self p (by omega)) hd))

lemma even_rule {a : ℕ → ℕ} {n : ℕ} (hn : 920 ≤ n)
    (h₀ : a 0 = 27) (h₁ : a 1 = 62) (h₂ : a 2 = 45)
    (hpre : ∀ j < n, IsLeast (admissible a j) (a (j+3)))
    (hg : a (n+3) = sInf (admissible a n)) (h : H2)
    (hx : 2 ∣ a n) (hy : ¬2 ∣ a (n+1)) (hz : 2 ∣ a (n+2)) :
    IsLeast (admissible a n) (a (n+3)) ∧ ¬2 ∣ a (n+3) := by
  have hne : (admissible a n).Nonempty := by
    by_cases ha : ∀ p : ℕ, p.Prime → p ∣ a (n+1) → p ∣ a n
    · obtain ⟨p,hp,hd,hs⟩ := h a n hn h₀ h₁ h₂ hpre hx hy hz ha
      exact unused_power hp hs (dvd_mul_of_dvd_right hd _)
    · push Not at ha
      obtain ⟨p,hp,hd,hs⟩ := ha
      exact unused_power hp hs (dvd_mul_of_dvd_left hd _)
  have hmin : IsLeast (admissible a n) (a (n+3)) := by
    rw [hg]
    exact ⟨Nat.sInf_mem hne,fun _ hmem => Nat.sInf_le hmem⟩
  refine ⟨hmin,fun hd => Nat.prime_two.not_dvd_one ?_⟩
  rw [← hmin.1.2.2.1]
  exact Nat.dvd_gcd hd hx

lemma odd_rule {a : ℕ → ℕ} {n : ℕ} (hn : 920 ≤ n)
    (h₀ : a 0 = 27) (h₁ : a 1 = 62) (h₂ : a 2 = 45)
    (hpre : ∀ j < n, IsLeast (admissible a j) (a (j+3)))
    (hg : a (n+3) = sInf (admissible a n)) (h : H1)
    (hx : ¬2 ∣ a n) (hy : 2 ∣ a (n+1)) (hz : ¬2 ∣ a (n+2)) :
    IsLeast (admissible a n) (a (n+3)) ∧ 2 ∣ a (n+3) := by
  have hne := unused_power Nat.prime_two hx (dvd_mul_of_dvd_left hy (a (n+2)))
  have hmin : IsLeast (admissible a n) (a (n+3)) := by
    rw [hg]
    exact ⟨Nat.sInf_mem hne,fun _ hmem => Nat.sInf_le hmem⟩
  refine ⟨hmin,?_⟩
  by_contra ho
  obtain ⟨k,hp,hlt,hcop,hnew⟩ := h a n hn h₀ h₁ h₂ hpre hx hy hz _ hmin.1 ho
  apply (not_le_of_gt hlt)
  apply hmin.2
  have hpos : 0 < 2*k := by omega
  refine ⟨hpos,hnew,((Nat.prime_two.coprime_iff_not_dvd.mpr hx).mul_left hcop).gcd_eq_one,?_⟩
  exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hpos)
    (Nat.dvd_gcd (dvd_mul_right 2 k) (dvd_mul_of_dvd_left hy _))

theorem main : H1 → H2 → type_of% @OMA.S_does_the_coprimality_rule_of_oeis_a379263_give_an_infinite_s_p_0136.main := by
  intro ho he
  obtain ⟨f,h₀,h₁,h₂,hg,hs⟩ := opening
  obtain ⟨a,ha,hrec⟩ := trajectory f
  have h0 := (ha 0 (by decide)).trans h₀
  have h1 := (ha 1 (by decide)).trans h₁
  have h2 := (ha 2 (by decide)).trans h₂
  refine ⟨a,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
  have steps (n : ℕ) (hn : 920 ≤ n) :
      (∀ j < n, IsLeast (admissible a j) (a (j+3))) ∧
      ((2 ∣ a n ∧ ¬2 ∣ a (n+1) ∧ 2 ∣ a (n+2)) ∨
       (¬2 ∣ a n ∧ 2 ∣ a (n+1) ∧ ¬2 ∣ a (n+2))) := by
    induction n, hn using Nat.le_induction with
    | base =>
      constructor
      · intro j hj
        rw [depends_on_prefix (f := a) (g := f) j (fun i hi => ha i (by omega)),
          ha (j+3) (by omega)]
        exact hg j hj
      · left
        rw [ha 920 (by decide),ha (920+1) (by decide),ha (920+2) (by decide)]
        exact hs
    | succ n hn ih =>
      have ext (h : IsLeast (admissible a n) (a (n+3))) :
          ∀ j < n+1, IsLeast (admissible a j) (a (j+3)) := by
        intro j hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
        · exact ih.1 j hlt
        · exact h
      rcases ih with ⟨hpre, ⟨hx,hy,hz⟩ | ⟨hx,hy,hz⟩⟩
      · obtain ⟨hmin,hodd⟩ := even_rule hn h0 h1 h2 hpre (hrec n hn) he hx hy hz
        exact ⟨ext hmin,Or.inr ⟨hy,hz,hodd⟩⟩
      · obtain ⟨hmin,heven⟩ := odd_rule hn h0 h1 h2 hpre (hrec n hn) ho hx hy hz
        exact ⟨ext hmin,Or.inl ⟨hy,hz,heven⟩⟩
  intro n
  exact (steps (920+n+1) (by omega)).1 n (by omega)

end OMA.R_does_the_coprimality_rule_of_oeis_a379263_give_an_infinite_s_p_0136_R1
