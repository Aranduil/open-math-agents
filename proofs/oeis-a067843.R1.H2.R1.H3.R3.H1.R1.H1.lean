import OMAReductions.R_oeis_a067843_R1_H2_R1_H3_R3_H1_R1

/-!
# A067843. A sharp product estimate for every positive even exponent

Credit: @jdehorty. Robert Israel's conjecture is at https://oeis.org/A067843.
The step and the outline for grouping incompatible primes are due to
@NikolaACTesla in PR 274891, following @MBimrose and the edge observation
of @joce. We use @MBimrose's square criterion for 3 from the imported reduction.

The Number Rosette comparison keeps one choice of exponent across every
divisor test. Six tables handle the posted range. A seventh covers every
greater even exponent. Each row trades its larger entries
for a single smaller prime, with both the cardinality cost and the product
cost accounted for. The proof even permits overlapping rows, because each
one consumes the part of the support that is still present.
-/

namespace A067843Comparison
open Finset

private abbrev Row := ℕ × List ℕ

private def reduced (l : List ℕ) : ℕ := (l.map (· - 1)).prod

private def bits : List ℕ → ℕ
  | [] => 0
  | q :: qs => 2^q ||| bits qs

private def mask : List Row → ℕ
  | [] => 0
  | (q, t) :: rs => bits (q :: t) ||| mask rs

private def valid (E : List ℕ) (B : ℕ) (a : Row) : Bool :=
  let q := a.1
  let t := a.2
  decide (2 ≤ q) && decide (q ≤ B) &&
    t.all (fun r => decide (q ≤ r) && decide ((r - 1) % q = 0)) &&
    (t.isEmpty || E.all (fun e => decide ((2 * 3^(e-1)) % q ≠ 1))) &&
    decide ((q - 1) * t.prod ≤ q * reduced t)



private def upper : ℕ := 0x6b506bcdca5df4bbd2551aab4f018715fb87eebb32741509f101072a786484ca5ea183bf848a3bded1e98b4bc15e7fbb97d1e822dedbcc59ac2b2d5c90ca358f02eaf4ec97ac12c9a8e56081870e5677acca1a5e0d5831a8abebf0b1161d5ca65790b6c37f049aa494a924770ecfe58d3dee3cb896e021ae7ae6731602ddb4f1fd3666c7161e257f125071dae6119d7710eb47684cab0b4ba84c1fc09561c4a02d709161d63152c9b59655342dffaa574d37e06f669bedef761aaee7bc4a568e8bb140ec5901e3a35e6c31bc753a854295d3f44b4f4c5c6f96bd8d54b077f790a5b1bba49e321e430d6a7bee9a7fd06605ce029b1f83fb8afdf6590c7b48b465d05161b8afbc1719257ae7c4b6b513f17bf702e3380a9b48b2d953941749768c35377c819443de93359c6ca2e7eec88a2766f19dd9b3d0ab1eaf28938b324ac6dc94d8e720aff51dee6cf9155f484daa741a343943e721f43a4d5e3c9c8b2abefb02497d8863d531075d8ac3c8f5029cc85866371e2ac08f51a38b1acc7d68db250ba75af1ea35317f4367ac68653297ba989221780ce2244ab69489dd76bfef7adbb38ac61a930e6afbc236bd5df10bb776b433d74e6506fcea2181ae8bc3ce029beadd5fbf20206e7b2c1d2ab961b853bf14b44cd795399f0470204e7a7081cb02fcd4af0decd2b4f346b3f83496163a74b68c9febdfa7e558ce84d58005f28eef7e7d57a3070c8125016fd3e8bf8ac20f3c358d7dfbff400011411861de94f955afa16186bcd90e099e38d1e2d280bf6c7da70c60deb4149f356f4b4ca37693f10460fb5a6057f934ecd93c92c44371590e1a2602634e97cfff826f78d066bcd555ac270010e375eb49caab162b58c1228d8e0a309abfe212c7f03d0cd08dd814bf98f2e821b315bb9f81feb1c6d8e0461594855e85cca7f64c49ed31b3d0210081243526dcc12725503a55d97a1f9138a403d1fd30fb6a3d1f6fba4047d2dce692e5147fcc443799da208c7d93971a883b9247aded7c9fe3085dd186644727e4159db3531b6b508c5cd8be80ed8a43345f17de9602f0190cd2db4bcf8a6668287beef22feb4023de8a145cc1931613e06c2ab8ae4b2ef98442633f6362da3554cd2e8a1482d7c1c05dc37f3f15b08a2a8030ff6330f474dda480f9e6828a89ef98197e21740d4931c7d9955f7753cc2c2293f120dc84748ef8ec0b983028ebed15f5da1c814e398985e03f45f26316178df3c2fc9e0e4c60af24c61f96eed8df33260d0f8f78804aaf07e629bf76fae2f21fc87206aad17ae3cac3869cec28e215b0080b35e2876849a6cc53d79b4c667af97efadd1926569b9891ea9d9e9c7cccf564e6d7eae1abba7a8b904ced9664680ef5ba070898b2bee701831d74f6c6e2645cc1748f36d309e0df4b7920f8cea12941a373c87a985349f0d32a74e2837dedf731dfc24b281e9b0362f78de04725d90586360049faffcffda118c90de2b26e3fd3adc4f7
private def lower : ℕ := 0x35a864e6fbf2f213b7eb4774842dee05a8efd125047b9e4cd5fae0bb7b48355a2fdeeb8f7b3fbecb19424426365d2d5b1dcebeaf682486453363af1ade780a9e4305b9bdf6b7d437cb8bc084eb4000a51129e01609e316de7d6b9b1f7d44f3458fb966d052b002aa43e5a37e4bbed60c35ebc07a28b370e80424d75d0dda0b89e7711d8ca61e8c4af718f9a33239fc8c762c81ebca0fd42086b5219c33e8c7d8458c0e8607075572e722bcb037486f4e85cf6fc87de555df173a1f69914c93c3f25fe14b66cc1d4b2b2f7d5d953d99c93b08c5ac012ed0e9e23c9b218a3089b57da6975b1d9329b77f827ff54bd1fed10a3733545ce0cf0ce6a86259390858b9b61c2117a4517fd22818f714bc073cd9ee5c87b8dbe4130e50fa2bfbaf44f025ab6c8c46d0d2d4048a5349c8e39685b1d2b1b0ff65c8851805504e91594d8115fe60721867e52a97cd9dce554bd1894c8e5f6747ee7a4644a911800e5774a109a8580850e8fe3dae30fd52b49009a64b6970adf29dc6a1dcef871358eb74c5b2046fd7ab1745822ad6ab5b1c3f005955cc8c41abac622bfb40ef432198bfeaf635144271cfbf886a370af0068a11ab26c00e98ca4668980386bfd0ac6e3f9575a78a2dd86a55c083526978c72415ea1fea3ef393a8cd3844f451d4359a0227bbeb889277266a081b4233d7d1bfc2cdd47708af746baab7542f23683ae4634c60b17fb0e10c92b47c11998b461c423e76472c1fb6ceefb3985b363e49d2958aa17aa25b2662661572e054b23b66e393362e4943c4fb8c6735824d570ad4925617400733f6deada35e963ba105cb07065bc04bfa90b16120683e8b3c46ce828a32c8cab757e084926c7b428d1103ccb238b9e19dbe7894f83d054fe674ee4e25f0f7e2f479bb6cae0196f7cb528f66899cca55d2636619faec909d6efc5b53121202cdc23d6b544daa6b9c040d3b5c6f07e91feb08b42210fd6c1491769004df074f65299f23ab7d7fada0a77d4ce36614935dbffdf187e583add5fd0196f7a5a458a169dea7c7d1cbd79a6627307dd34186e17c8941f73baeb502774aea195f92659260390d3eddd9391171573b9e88366d947083abbc976a62db52489cc4a81ed11ff8504689f00390f50f944b472c692b72dc6572ee0ab00731a06c9770f224fb15987630a3647d90066ae1fa4a2ef78c9b0ddbc42ee85bdc20e218205ca130ae7e4b4a4a3c5876a169e3e7fd0b71c45e425fbb75ba68aa800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def check (E : List ℕ) (B skip : ℕ) (rs : List Row) (target : ℕ) : Bool :=
  let c := rs.map Prod.fst
  let want := target &&& (2^B - 1)
  rs.all (valid E B) &&
    decide (want &&& (bits [skip] ||| mask rs) = want) &&
    decide (c.prod * lower ≤ upper * reduced c) &&
    (decide (upper * 19681 ≤ c.prod * B) ||
      E.all (fun e => decide (upper * 19681 ≤ 2 * (2^(rs.length+1) - 1)^e)))

private def wt (p : ℕ) : ℚ := ((p - 1 : ℕ) : ℚ) / p

private theorem wt_nonneg (p : ℕ) : 0 ≤ wt p := by
  unfold wt
  positivity

private theorem wt_le (p : ℕ) (hp : 0 < p) : wt p ≤ 1 := by
  unfold wt
  apply (div_le_iff₀ (by positivity : (0:ℚ) < p)).mpr
  rw [one_mul]
  exact_mod_cast Nat.sub_le p 1

private theorem wt_pos (p : ℕ) (hp : 2 ≤ p) : 0 < wt p := by
  have : 0 < p - 1 := by omega
  unfold wt
  positivity

private theorem wt_mono {p q : ℕ} (hp : 2 ≤ p) (h : p ≤ q) : wt p ≤ wt q := by
  have hq : 2 ≤ q := by omega
  unfold wt
  rw [div_le_div_iff₀ (by positivity) (by positivity), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  have h' : (p : ℚ) ≤ q := by exact_mod_cast h
  nlinarith

private theorem red_ratio {l : List ℕ} :
    (l.map wt).prod = (reduced l : ℚ) / l.prod := by
  induction l with
  | nil => simp [reduced]
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, ih, wt, reduced, Nat.cast_mul]
    rw [div_mul_div_comm]

private theorem prod_pos_list {l : List ℕ} (h : ∀ p ∈ l, 2 ≤ p) : 0 < l.prod := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.mem_cons, forall_eq_or_imp, List.prod_cons] at *
    exact Nat.mul_pos (by omega) (ih h.2)

private theorem sublist_bound (l : List ℕ) (hl : ∀ r ∈ l, 2 ≤ r)
    (A : Finset ℕ) (ha : ∀ r ∈ A, r ∈ l) :
    (l.map wt).prod ≤ ∏ r ∈ A, wt r := by
  induction l generalizing A with
  | nil =>
    have : A = ∅ := Finset.eq_empty_of_forall_notMem (fun r hr => by simpa using ha r hr)
    simp [this]
  | cons p l ih =>
    have hp := hl p (by simp)
    have hl' : ∀ r ∈ l, 2 ≤ r := fun r hr => hl r (by simp [hr])
    rw [List.map_cons, List.prod_cons]
    by_cases h : p ∈ A
    · rw [← Finset.mul_prod_erase A wt h]
      apply mul_le_mul_of_nonneg_left _ (wt_nonneg p)
      apply ih hl'
      intro r hr
      obtain ⟨hne, hr'⟩ := Finset.mem_erase.mp hr
      exact (List.mem_cons.mp (ha r hr')).resolve_left hne
    · have h' : (l.map wt).prod ≤ ∏ r ∈ A, wt r := by
        apply ih hl'
        intro r hr
        exact (List.mem_cons.mp (ha r hr)).resolve_left (by rintro rfl; contradiction)
      exact (mul_le_mul_of_nonneg_left h' (wt_nonneg p)).trans
        (mul_le_of_le_one_left (Finset.prod_nonneg (fun i _ => wt_nonneg i)) (wt_le p (by omega)))

private theorem from_bit {l : List ℕ} {p : ℕ} (h : (bits l).testBit p = true) : p ∈ l := by
  induction l with
  | nil => simp [bits] at h
  | cons q l ih =>
    simp only [bits, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
    exact List.mem_cons.mpr (h.imp Eq.symm ih)

private def edges (e : ℕ) (S : Finset ℕ) : Prop :=
  ∀ q ∈ S, ∀ r ∈ S, q ∣ r - 1 → 2 * (3 : ZMod q)^(e-1) = 1

private theorem row_bound {E : List ℕ} {e B q : ℕ} {t : List ℕ} {S A : Finset ℕ}
    (he : e ∈ E) (h : valid E B (q,t) = true) (hedge : edges e S)
    (ha : A ⊆ S) (hr : ∀ r ∈ A, r ∈ q :: t) :
    2 ≤ q ∧ q ≤ B ∧ (∀ r ∈ A, q ≤ r) ∧ wt q ≤ ∏ r ∈ A, wt r := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨hq,hB⟩,ht⟩,hE⟩,hprod⟩ := h
  refine ⟨hq,hB,fun r h' => ?_,?_⟩
  · rcases List.mem_cons.mp (hr r h') with rfl|hh
    · exact le_rfl
    exact (ht r hh).1
  by_cases hqA : q ∈ A
  · have hsingle : A = {q} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨hqA,?_⟩
      intro r hrA
      rcases List.mem_cons.mp (hr r hrA) with h'|h'
      · exact h'
      have htne : t ≠ [] := by rintro rfl; simp at h'
      have heq := hedge q (ha hqA) r (ha hrA) (Nat.dvd_of_mod_eq_zero (ht r h').2)
      have hz : ((2 * 3^(e-1) : ℕ) : ZMod q) = 1 := by simpa using heq
      have : (2 * 3^(e-1)) % q = 1 := by
        simpa only [ZMod.val_natCast, ZMod.val_one'' (by omega : q ≠ 1)] using congrArg ZMod.val hz
      exact False.elim ((hE.resolve_left htne e he) this)
    simp [hsingle]
  · have hl : ∀ r ∈ t, 2 ≤ r := fun r h => hq.trans (ht r h).1
    refine le_trans ?_ (sublist_bound t hl A (fun r hrA =>
      (List.mem_cons.mp (hr r hrA)).resolve_left (by rintro rfl; contradiction)))
    have htpos := prod_pos_list hl
    rw [red_ratio, wt, div_le_div_iff₀ (by positivity) (by positivity), mul_comm (reduced t : ℚ)]
    exact_mod_cast hprod

/-- Count unassigned large primes in i and empty rows in j. Both the product
    and cardinality inequalities use these same counts. -/
private theorem account {E : List ℕ} {e B : ℕ} (he : e ∈ E) (hb : 2 ≤ B)
    (rs : List Row) (hc : rs.all (valid E B) = true) (S : Finset ℕ)
    (hedge : edges e S) (cover : ∀ p ∈ S, p < B → (mask rs).testBit p = true) :
    ∃ i j : ℕ, rs.length + i ≤ S.card + j ∧
      (rs.map Prod.fst).prod * B^i ≤ (∏ p ∈ S, p) * B^j ∧
      ((rs.map Prod.fst).map wt).prod * wt B ^ i ≤ (∏ p ∈ S, wt p) * wt B ^ j := by
  induction rs generalizing S with
  | nil =>
    have ht : ∀ r ∈ S, B ≤ r := by
      intro r hr
      by_contra! h
      have := cover r hr h
      simp [mask] at this
    refine ⟨S.card,0,by simp,?_,?_⟩
    · simp only [List.map_nil, List.prod_nil, one_mul, pow_zero, mul_one]
      simpa using Finset.prod_le_prod' (s := S) (f := fun _ => B) (g := fun x => x) ht
    · simp only [List.map_nil, List.prod_nil, one_mul, pow_zero, mul_one]
      simpa using Finset.prod_le_prod (s := S) (f := fun _ => wt B) (g := wt)
        (fun _ _ => wt_nonneg B) (fun r h => wt_mono hb (ht r h))
  | cons row rs ih =>
    obtain ⟨q,t⟩ := row
    let A := S.filter (fun p => p ∈ q :: t)
    have ha : A ⊆ S := Finset.filter_subset _ _
    have hs : S \ A ⊆ S := Finset.sdiff_subset
    have he' : edges e (S \ A) := fun p hp r hr => hedge p (hs hp) r (hs hr)
    have hcov : ∀ p ∈ S \ A, p < B → (mask rs).testBit p = true := by
      intro p hp hpb
      have h := cover p (hs hp) hpb
      rw [mask, Nat.testBit_or, Bool.or_eq_true] at h
      exact h.resolve_left (fun hh => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨hs hp,from_bit hh⟩))
    rw [List.all_cons, Bool.and_eq_true] at hc
    obtain ⟨h0,h1⟩ := hc
    obtain ⟨i,j,hc',hp',hw'⟩ := ih h1 _ he' hcov
    obtain ⟨hq, hB, hmin, hw⟩ := row_bound he h0 hedge ha (fun _ h => (mem_filter.mp h).2)
    have hcard := Finset.card_sdiff_add_card_eq_card ha
    simp only [List.length_cons,List.map_cons,List.prod_cons]
    rcases A.eq_empty_or_nonempty with h | h
    · rw [h, Finset.sdiff_empty] at hp' hw'
      refine ⟨i,j+1,by omega,?_,?_⟩
      · rw [mul_assoc,pow_succ',mul_left_comm _ B]
        exact Nat.mul_le_mul hB hp'
      · rw [mul_assoc,pow_succ',mul_left_comm _ (wt B)]
        exact mul_le_mul (wt_mono hq hB) hw'
          (mul_nonneg (by rw [red_ratio]; positivity) (pow_nonneg (wt_nonneg B) _)) (wt_nonneg B)
    · have hpos := Finset.card_pos.mpr h
      obtain ⟨p,hp⟩ := h
      have hmul : q ≤ ∏ x ∈ A, x := by
        have hh : (∏ x ∈ ({p} : Finset ℕ), x) ≤ ∏ x ∈ A, x :=
          Finset.prod_le_prod_of_subset_of_one_le (f := fun x : ℕ => x) (Finset.singleton_subset_iff.mpr hp)
            (fun _ _ => Nat.zero_le _) (fun r hr _ => by have := hmin r hr; omega)
        exact (hmin p hp).trans (by simpa using hh)
      refine ⟨i,j,by omega,?_,?_⟩
      · rw [mul_assoc, ← Finset.prod_sdiff ha, mul_comm _ (∏ x ∈ A, x), mul_assoc]
        exact Nat.mul_le_mul hmul hp'
      · rw [mul_assoc, ← Finset.prod_sdiff ha, mul_comm _ (∏ x ∈ A, wt x), mul_assoc]
        exact mul_le_mul hw hw'
          (mul_nonneg (by rw [red_ratio]; positivity) (pow_nonneg (wt_nonneg B) _))
          (Finset.prod_nonneg (fun x _ => wt_nonneg x))

private theorem account_bound {E : List ℕ} {e B skip target : ℕ} {rs : List Row}
    (he : e ∈ E) (hb : 2 ≤ B) (S : Finset ℕ) (hs : ∀ p ∈ S, 2 ≤ p)
    (hedge : edges e S) (hc : check E B skip rs target = true)
    (cover : ∀ p ∈ S, p < B → target.testBit p = true) (no : skip ∉ S)
    (prodLim : (∏ p ∈ S, p) < upper * 19681) (sizeLim : 2 * (2^S.card - 1)^e < upper * 19681) :
    (∏ p ∈ S, p) * lower ≤ upper * (∏ p ∈ S, (p-1)) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hc
  obtain ⟨⟨⟨good,cm⟩,rat⟩,lim⟩ := hc
  have maskS : ∀ p ∈ S, p < B → (mask rs).testBit p = true := by
    intro p hp hpB
    have h := congrArg (fun z : ℕ => z.testBit p) cm
    have hskip : skip ≠ p := by rintro rfl; exact no hp
    simpa [bits, cover p hp hpB, hpB, Nat.testBit_two_pow_of_ne hskip] using h
  obtain ⟨i,j,hsize,hprod,hwt⟩ := account he hb rs good S hedge maskS
  have hij : i ≤ j := by
    by_contra! hij
    rcases lim with lim|lim
    · have l : upper * 19681 * B^j ≤ (∏ p ∈ S, p) * B^j :=
        calc
          _ ≤ (rs.map Prod.fst).prod * B * B^j := Nat.mul_le_mul_right _ lim
          _ = (rs.map Prod.fst).prod * B^(j+1) := by rw [mul_assoc, pow_succ']
          _ ≤ (rs.map Prod.fst).prod * B^i :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hij)
          _ ≤ _ := hprod
      exact (not_le.mpr prodLim) (Nat.le_of_mul_le_mul_right l (by positivity))
    · have hle : upper * 19681 ≤ 2 * (2^(rs.length + 1) - 1)^e := by
        exact of_decide_eq_true (List.all_eq_true.mp lim e he)
      have hpow : 2^(rs.length + 1) ≤ (2:ℕ)^S.card :=
        Nat.pow_le_pow_right (by decide) (by omega)
      exact (not_le.mpr sizeLim) (hle.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) _)))
  have hcomp : ((rs.map Prod.fst).map wt).prod ≤ ∏ p ∈ S, wt p := by
    apply le_of_mul_le_mul_right _ (pow_pos (wt_pos B hb) i)
    refine hwt.trans (mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg (fun r _ => wt_nonneg r)))
    exact pow_le_pow_of_le_one (wt_nonneg B) (wt_le B (by omega)) hij
  have hcent : 0 < (rs.map Prod.fst).prod := by
    apply prod_pos_list
    intro x hx
    obtain ⟨⟨q,t⟩,hqt,rfl⟩ := List.mem_map.mp hx
    have h := List.all_eq_true.mp good (q,t) hqt
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1.1
  have hu : 0 < upper := by decide +kernel
  have hsprod : 0 < ∏ p ∈ S, p := Finset.prod_pos (fun p hp => by have := hs p hp; omega)
  rw [red_ratio] at hcomp
  have hm : (lower : ℚ) / upper ≤ (∏ p ∈ S, wt p) := by
    refine le_trans ?_ hcomp
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hu) (Nat.cast_pos.mpr hcent), mul_comm, mul_comm _ (upper : ℚ)]
    exact_mod_cast rat
  unfold wt at hm
  rw [Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod,
    div_le_div_iff₀ (Nat.cast_pos.mpr hu) (Nat.cast_pos.mpr hsprod), mul_comm, mul_comm _ (upper : ℚ)] at hm
  exact_mod_cast hm

private def sieve : ℕ := 0x20000000000002080000800000800020080000080002080020800002000022000000880020000000000000800020000002080002000000080000000020000020000000000000000002800000080020800022000000080000800000000022800000000020080000800000000022080020000020800000800020080000800000000000000000000000000002000000080000800002000022080002080020000000080000000020000002880002800020000000000002080000800002000020800002800002000020000002880000000000000022080020000002080020800002000000080020080000800020800002000002000002080000080020080000000000000020000022000000080000800002080020880002080000080002000002000000800020800000080000000002000000800002880020800000800002000020080020000000000002000020080002080000080000800002000020000000800000080020800000000000000000080002000000880000000022080002800000880000000002000000000000000020800000000000000022080000000002080020080000800020000002080022000020800000000000000000000000800000800000000022000002000000800000000000800002000002080002800000080000000002000020880020800020080000000000000000880002880020080002000020000000800000800000000000000020080000080020000000800002800000080002080002800020880002000002000002080020000020080002000020080022000020000000000000000000000020880002080000000000800000080000880020000000880000800022080022000000080020000000800020000002800000080020800000800000000000000002800000880002000000000000080000880000800002000000080000000000800000000000800000000000080000880000000000000000080020000000880000000002000020000022000000000020000000800020000020800002080020000002800000000002080020000000000000000002000002000000800020800002000022080020000000800000080000000002080000080002000020080000000002080000880000800020880000000000000022000002880000880000800020000020880022000000000002000020000000800000080000880002000002000000800020800000080002000002000002080000800000800000800002080022000022000000080000000000000000000002000020800002800000080020000000080020800000800022000002800002080000000000000020080002000020880020800000000000000002880020800020880000000000080020000002000000000000000022000022080000000020000000800002080000880000880000800000800000000002800002000000080000800022080000000020000000000002800000080022000020880020080000000000000002080020000020080000000000080000080020800000000000800020080002000022080020000000000002080000880020800020000000800000080002000000800000880000000000000000800002000000800002000020000002880020880000800000000022000000800020000000880000800020000020000002800000000000000020080000080000880000080000800002080000880002800020880002800002000020000002080020880002000000000000880020000000000000800020000022800020080000000000000022000000800020080000000002800020000000080020000000000000000000080000080002080020000002800000080000800022080000000000000020000020800000880000880002000022080002080022000020800002000000000020000020080000880002000020000000080000880020880000000002000002000002000000000000000000000022800002000000080002000000000020800022800020080000800002080002000000080020000000800020000022080020000020800000000000000022000000880000880002000000000000000000880020800002800022000020080002800000080000000002080002000002000020000002000002000000000020880020080000000002000000800002800020800000800002000000080020000000800002800000000020880000080020800002000000000002800000080000000000800020080002000020000000080000800022080002880002000000000002000000080000080000000020080002800002000020800000800020800000000022080020000020080000800002000020080002080020880020000000000020000002000000880000800002800022080000080020800000880000000022000020800022080020080002800000000000800022080000000002800020000020800002080000080000800020000000880020080020800002800020000022880002000020080000000000000002080000800000080000800020080002080022800000800000800000000020800000000000000002800000000000800022080000800000800002080020000000080000800002000000000022080020080000800002000020000020800020080020080000000002000002800020080020080002000002000022000022800000080000800002080000080020880020000000000000080020880002000000800000000020000022000002800000080000800022080022800000080000800000000020080020080022800000080000000022000002000020800020000002800000080002080000000000080000000022000000880002880000000002800000000000080002000000880002800000080022000000800020800000800022080022000000080020000000000020080002880022880000880000000022000002800000000020880002000000000022080000800000800000800022080020880020000020000002000000080020000020880000080002000022080002800002880020800000800002080022080020000020000000000020000022880000800000800002000002000002080020080020080000000002000020080022800000880000800000080000800022880000080000800000000000000020800000000002800022080020000002000020800002000020080002800002080020800000000020080002800022000000800000000022000000880000880000880000800020080020080022000000880000800020080022000020880000080002800002080020080000080020880000800022000002800002000020880000800002080022880020080020800002800000080022800020880020080000000022000002880020880020880020

private def point (p : ℕ) : Bool :=
  decide (p < 5) ||
  (if p ≤ 139 then !decide p.Prime else !decide (p.gcd ((Nat.factorial 139)) = 1)) ||
  sieve.testBit p

private def segment : ℕ → Bool
  | 0 => true
  | n+1 => (point (24*n+1) && point (24*n+5) &&
    point (24*n+19) && point (24*n+23)) && segment n

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem scanned : segment 820 = true := by decide +kernel

private theorem in_segment (n i : ℕ) (hi : i < n) (h : segment n = true) :
    point (24*i+1) = true ∧ point (24*i+5) = true ∧
    point (24*i+19) = true ∧ point (24*i+23) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [segment, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
    · simpa only [Bool.and_eq_true, and_assoc] using h.1
    exact ih lt h.2

private theorem sieved (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hB : p < 19681)
    (hr : p%24 = 1 ∨ p%24 = 5 ∨ p%24 = 19 ∨ p%24 = 23) :
    sieve.testBit p = true := by
  obtain ⟨h1,h2,h3,h4⟩ := in_segment 820 (p / 24) (by omega) scanned
  have h : point p = true := by
    rcases hr with h | h | h | h
    · rwa [show 24 * (p / 24) + 1 = p by omega] at h1
    · rwa [show 24 * (p / 24) + 5 = p by omega] at h2
    · rwa [show 24 * (p / 24) + 19 = p by omega] at h3
    · rwa [show 24 * (p / 24) + 23 = p by omega] at h4
  have hn : ¬ p < 5 := by omega
  by_cases hsmall : p ≤ 139
  · simpa [point, hn, hsmall, hp] using h
  have hg : p.gcd (Nat.factorial 139) = 1 := hp.coprime_factorial_of_lt (by omega)
  simpa [point, hn, hsmall, hg] using h

private def Admissible (e : ℕ) (S : Finset ℕ) : Prop :=
  ∀ r ∈ S, Nat.Prime r ∧ 5 ≤ r ∧ ∃ x : ℕ, (2*x^e) % r = 3 % r

private theorem transfer {p x e : ℕ} (h : (2 * x^e) % p = 3 % p) :
    2 * (x : ZMod p)^e = 3 := by
  have hz := congrArg (fun z : ℕ => (z : ZMod p)) h
  simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at hz
  exact hz

private theorem forbidden {e p t : ℕ} {S : Finset ℕ} (hs : Admissible e S) (ht : t ∣ e)
    (obstruction : ∀ y : ZMod p, 2 * y^t ≠ 3) : p ∉ S := by
  intro h
  obtain ⟨x,hx⟩ := (hs p h).2.2
  obtain ⟨s, rfl⟩ := ht
  apply obstruction ((x : ZMod p)^s)
  rw [← pow_mul, mul_comm s t]
  exact transfer hx

private theorem residues
    (hThree : ∀ {p : ℕ}, p.Prime → p ≠ 2 → p ≠ 3 →
      (IsSquare (3 : ZMod p) ↔ p%12 = 1 ∨ p%12 = 11))
    {p x e : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (he : Even e)
    (h : (2 * x^e) % p = 3 % p) :
    p%24 = 1 ∨ p%24 = 5 ∨ p%24 = 19 ∨ p%24 = 23 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 : p ≠ 2 := by omega
  have h3 : p ≠ 3 := by omega
  have hn : p % 3 ≠ 0 := by
    intro hz
    exact h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero hz)).symm
  have ho := (hp.mod_two_eq_one_iff_ne_two).mpr h2
  have hx := transfer h
  obtain ⟨m, hm⟩ := he
  rw [hm,pow_add] at hx
  have hs : IsSquare ((x : ZMod p)^m * (x : ZMod p)^m) := ⟨_,rfl⟩
  have h3z : (3:ZMod p) ≠ 0 := by
    intro h0
    have : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h0)
    exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp this)
  have hz : (x : ZMod p)^m * (x : ZMod p)^m ≠ 0 := by
    intro h0
    rw [h0,mul_zero] at hx
    exact h3z hx.symm
  have hi : IsSquare (2 : ZMod p) ↔ IsSquare (3 : ZMod p) := by
    constructor
    · intro hsq
      rw [← hx]
      exact hsq.mul hs
    · intro hsq
      have hd := hsq.div hs
      rw [← hx, mul_div_cancel_right₀ _ hz] at hd
      exact hd
  rw [ZMod.exists_sq_eq_two_iff h2, hThree hp h2 h3] at hi
  omega
private def exps0 : List ℕ := [2, 10, 14, 22, 46, 62]

set_option maxRecDepth 8000 in
private def table0 : List Row := [
  (5,[]), (19,[191, 457, 571, 647, 1103, 1483, 1559, 1901, 2281, 2357, 2851, 2927, 3307, 4219, 4561, 4637, 4751, 6043, 6841, 6917, 7297, 7411, 7487, 7753, 7829, 7867, 8209, 8741, 8779, 9311, 9767, 10223, 11059, 11933, 11971, 12503, 12959, 13339, 13681, 13757, 14251, 14327, 14593, 14669, 14783, 15581, 15619, 16417, 16493, 16607, 16987, 17443, 17519, 18773, 19267, 19609]), (23,[47, 139, 461, 599, 691, 1013, 1151, 1657, 2347, 3221, 3313, 3359, 3911, 4003, 4463, 4877, 4969, 5107, 5521, 5659, 5981, 6073, 6211, 6763, 7177, 8419, 8971, 9293, 9431, 10627, 10949, 11087, 11593, 11731, 12697, 12743, 13249, 13709, 14813, 14951, 16561, 16699, 17021, 17159, 17573, 18217]), (29,[523, 1277, 1973, 2089, 3191, 4177, 4583, 5279, 5569, 6091, 6961, 7541, 8179, 8237, 8353, 8933, 9049, 9629, 10151, 10267, 10847, 11717, 11833, 12239, 12413, 13109, 13921, 15139, 15313, 17401, 17807, 17923, 17981, 18097, 18503, 18793, 19373, 19489]), (43,[173, 431, 1033, 1291, 2237, 3527, 4129, 5333, 5419, 5591, 6451, 8429, 9461, 9547, 9719, 10321, 11353, 11783, 13417, 14449, 14621, 14879, 15739, 16943, 18749]), (53,[743, 1061, 2333, 3499, 6361, 7103, 8693, 9859, 10177, 11131, 12721, 13463, 13781, 14947, 15053, 16007, 17491, 17597, 18869, 19081]),
  (67,[269, 1609, 1877, 2011, 3217, 5227, 6701, 8443, 9649, 11257, 11927, 13267, 14741, 16349, 17957]), (71,[1847, 2131, 5113, 6959, 7243, 8521, 8663, 9941, 10651, 12071, 13633, 17041, 17183, 17467, 18461]), (73,[293, 1607, 1753, 3067, 3797, 6571, 6863, 8761, 10513, 11827, 12119, 15331, 16061, 19273]), (97,[389, 1747, 4657, 6791, 8731, 11447, 16103, 18043, 19013]), (101,[4243, 6263, 6869, 9091, 9697, 15959, 16363, 18787]), (149,[2087, 2683, 9239, 10133, 10729, 13411, 17881]),
  (163,[653, 8803, 13367, 15649, 16301]), (167,[5011, 7349, 8017, 16033]), (193,[773, 10037, 12739, 18143, 19301]), (197,[3547, 4729, 8669, 13003, 13397, 18913]), (211,[2111, 10973, 15193]), (239,[479, 5737, 12907, 16253, 17209]),
  (241,[4339, 5303, 15907, 16871]), (263,[1579, 5261, 13151, 19463]), (283,[1699, 6793, 9623, 14717]), (307,[1229, 7369, 8597, 14737]), (311,[1867, 6221, 8087, 14929, 15551]), (313,[13147]),
  (317,[15217]), (331,[1987, 9931, 15889]), (337,[6067, 8089, 9437]), (359,[719, 10771, 15797, 19387]), (379,[10613]), (383,[11491]),
  (409,[1637, 8999, 9817]), (433,[1733]), (499,[1997]), (503,[3019, 10061, 12073, 15091]), (509,[7127, 10181]), (547,[5471, 16411]),
  (557,[]), (577,[2309]), (601,[16829]), (619,[2477, 17333]), (643,[]), (673,[2693]),
  (677,[9479, 16249]), (701,[12619]), (739,[2957, 17737]), (769,[18457]), (787,[4723]), (797,[11159, 14347]),
  (811,[8111]), (821,[14779, 16421]), (839,[]), (859,[]), (863,[5179]), (883,[3533, 8831]),
  (887,[5323]), (907,[5443]), (911,[1823]), (937,[]), (941,[]), (983,[19661]),
  (1009,[]), (1031,[2063]), (1051,[]), (1109,[15527]), (1123,[4493]), (1129,[4517]),
  (1153,[]), (1171,[7027]), (1181,[]), (1201,[]), (1223,[2447]), (1249,[]),
  (1297,[5189]), (1301,[]), (1319,[]), (1321,[]), (1367,[]), (1373,[]),
  (1439,[2879]), (1459,[14591]), (1487,[8923]), (1489,[]), (1493,[]), (1511,[3023, 9067]),
  (1531,[9187]), (1583,[3167]), (1613,[]), (1627,[]), (1709,[]), (1723,[17231]),
  (1777,[7109]), (1801,[]), (1871,[]), (1873,[]), (1949,[]), (1993,[]),
  (2017,[8069]), (2039,[4079]), (2069,[]), (2083,[]), (2113,[]), (2137,[]),
  (2141,[]), (2161,[]), (2179,[]), (2203,[13219]), (2207,[]), (2213,[]),
  (2251,[]), (2351,[4703, 14107]), (2371,[]), (2377,[]), (2381,[]), (2399,[4799]),
  (2423,[]), (2467,[]), (2473,[]), (2521,[]), (2539,[]), (2543,[5087, 15259]),
  (2549,[]), (2591,[]), (2593,[]), (2617,[]), (2621,[]), (2659,[]),
  (2663,[]), (2687,[]), (2689,[]), (2707,[]), (2711,[16267]), (2713,[10853]),
  (2731,[]), (2741,[]), (2789,[]), (2803,[11213]), (2833,[]), (2837,[]),
  (2857,[]), (2861,[]), (2903,[5807, 17419]), (2909,[]), (2953,[11813]), (2971,[17827]),
  (2999,[]), (3001,[]), (3049,[12197]), (3119,[]), (3121,[]), (3163,[12653, 18979]),
  (3169,[]), (3187,[]), (3259,[13037]), (3331,[]), (3361,[]), (3389,[]),
  (3407,[]), (3413,[]), (3433,[]), (3457,[13829]), (3461,[]), (3529,[]),
  (3557,[]), (3571,[]), (3581,[]), (3623,[7247]), (3643,[]), (3671,[]),
  (3673,[]), (3677,[]), (3691,[]), (3697,[]), (3701,[]), (3719,[]),
  (3739,[14957]), (3767,[]), (3769,[15077]), (3793,[15173]), (3821,[]), (3863,[7727]),
  (3889,[]), (3907,[15629]), (3917,[]), (3931,[]), (3989,[]), (4007,[]),
  (4013,[]), (4027,[]), (4051,[]), (4057,[16229]), (4099,[]), (4127,[]),
  (4133,[]), (4153,[]), (4157,[]), (4201,[]), (4229,[]), (4253,[]),
  (4271,[8543]), (4273,[17093]), (4297,[17189]), (4349,[]), (4363,[]), (4373,[]),
  (4391,[8783]), (4397,[]), (4421,[]), (4441,[]), (4483,[]), (4507,[]),
  (4513,[]), (4603,[18413]), (4651,[]), (4679,[]), (4733,[]), (4801,[]),
  (4871,[9743]), (4919,[9839]), (4943,[9887]), (4967,[]), (4973,[]), (4987,[]),
  (4993,[]), (5021,[]), (5039,[10079]), (5059,[]), (5209,[]), (5231,[10463]),
  (5233,[]), (5237,[]), (5281,[]), (5309,[]), (5347,[]), (5351,[]),
  (5381,[]), (5399,[10799]), (5449,[]), (5477,[]), (5501,[]), (5519,[]),
  (5563,[]), (5573,[]), (5639,[11279]), (5641,[]), (5669,[]), (5683,[]),
  (5689,[]), (5693,[]), (5711,[11423]), (5717,[]), (5741,[]), (5779,[]),
  (5783,[]), (5813,[]), (5827,[]), (5851,[]), (5857,[]), (5861,[]),
  (5879,[]), (5881,[]), (5903,[11807]), (5923,[]), (5927,[]), (5953,[]),
  (6029,[]), (6047,[]), (6053,[]), (6101,[]), (6121,[]), (6143,[]),
  (6163,[]), (6173,[]), (6197,[]), (6217,[]), (6269,[]), (6287,[]),
  (6311,[]), (6317,[]), (6337,[]), (6359,[]), (6379,[]), (6389,[]),
  (6427,[]), (6481,[]), (6529,[]), (6547,[]), (6551,[13103]), (6553,[]),
  (6577,[]), (6581,[]), (6599,[]), (6619,[]), (6653,[]), (6673,[]),
  (6691,[]), (6719,[]), (6883,[]), (6907,[]), (6911,[]), (6983,[13967]),
  (7013,[]), (7057,[]), (7079,[14159]), (7129,[]), (7151,[14303]), (7219,[]),
  (7229,[]), (7253,[]), (7321,[]), (7393,[]), (7417,[]), (7459,[]),
  (7489,[]), (7507,[]), (7517,[]), (7537,[]), (7559,[]), (7561,[]),
  (7583,[]), (7589,[]), (7603,[]), (7607,[]), (7681,[]), (7699,[]),
  (7703,[]), (7723,[]), (7757,[]), (7823,[15647]), (7853,[]), (7873,[]),
  (7877,[]), (7901,[]), (7919,[]), (7949,[]), (7963,[]), (7993,[]),
  (8011,[]), (8039,[]), (8059,[]), (8093,[]), (8117,[]), (8161,[]),
  (8231,[]), (8233,[]), (8329,[]), (8377,[]), (8423,[]), (8447,[]),
  (8467,[]), (8501,[]), (8539,[]), (8563,[]), (8573,[]), (8641,[]),
  (8689,[]), (8707,[]), (8713,[]), (8737,[]), (8807,[]), (8837,[]),
  (8861,[]), (8929,[]), (8951,[17903]), (9001,[]), (9029,[]), (9043,[]),
  (9173,[]), (9221,[]), (9241,[]), (9283,[]), (9337,[]), (9341,[]),
  (9403,[]), (9413,[]), (9433,[]), (9533,[]), (9551,[]), (9601,[]),
  (9619,[]), (9643,[]), (9677,[]), (9721,[]), (9739,[]), (9749,[]),
  (9769,[]), (9787,[]), (9791,[19583]), (9811,[]), (9883,[]), (9907,[]),
  (10007,[]), (10009,[]), (10099,[]), (10103,[]), (10243,[]), (10247,[]),
  (10253,[]), (10271,[]), (10273,[]), (10301,[]), (10343,[]), (10369,[]),
  (10391,[]), (10459,[]), (10487,[]), (10531,[]), (10559,[]), (10589,[]),
  (10607,[]), (10631,[]), (10657,[]), (10709,[]), (10723,[]), (10733,[]),
  (10753,[]), (10781,[]), (10867,[]), (10891,[]), (10939,[]), (10987,[]),
  (10993,[]), (11069,[]), (11083,[]), (11093,[]), (11113,[]), (11117,[]),
  (11161,[]), (11251,[]), (11261,[]), (11299,[]), (11329,[]), (11351,[]),
  (11399,[]), (11443,[]), (11467,[]), (11471,[]), (11497,[]), (11519,[]),
  (11549,[]), (11587,[]), (11597,[]), (11617,[]), (11621,[]), (11689,[]),
  (11779,[]), (11789,[]), (11831,[]), (11903,[]), (11909,[]), (11923,[]),
  (11953,[]), (11981,[]), (12043,[]), (12049,[]), (12097,[]), (12101,[]),
  (12143,[]), (12149,[]), (12163,[]), (12211,[]), (12241,[]), (12263,[]),
  (12269,[]), (12289,[]), (12379,[]), (12409,[]), (12433,[]), (12437,[]),
  (12451,[]), (12457,[]), (12479,[]), (12527,[]), (12547,[]), (12553,[]),
  (12577,[]), (12601,[]), (12647,[]), (12671,[]), (12763,[]), (12791,[]),
  (12821,[]), (12841,[]), (12889,[]), (12893,[]), (12911,[]), (12917,[]),
  (12941,[]), (12979,[]), (12983,[]), (13007,[]), (13009,[]), (13033,[]),
  (13099,[]), (13127,[]), (13171,[]), (13177,[]), (13229,[]), (13291,[]),
  (13297,[]), (13421,[]), (13441,[]), (13469,[]), (13487,[]), (13513,[]),
  (13537,[]), (13613,[]), (13627,[]), (13679,[]), (13723,[]), (13729,[]),
  (13751,[]), (13799,[]), (13873,[]), (13877,[]), (13901,[]), (13963,[]),
  (13997,[]), (14011,[]), (14083,[]), (14087,[]), (14207,[]), (14281,[]),
  (14323,[]), (14401,[]), (14419,[]), (14423,[]), (14447,[]), (14519,[]),
  (14543,[]), (14549,[]), (14563,[]), (14639,[]), (14683,[]), (14713,[]),
  (14731,[]), (14759,[]), (14827,[]), (14831,[]), (14851,[]), (14923,[]),
  (15073,[]), (15101,[]), (15121,[]), (15149,[]), (15187,[]), (15241,[]),
  (15263,[]), (15269,[]), (15287,[]), (15289,[]), (15307,[]), (15359,[]),
  (15361,[]), (15383,[]), (15413,[]), (15427,[]), (15451,[]), (15461,[]),
  (15601,[]), (15643,[]), (15667,[]), (15671,[]), (15749,[]), (15767,[]),
  (15773,[]), (15787,[]), (15791,[]), (15817,[]), (15859,[]), (15887,[]),
  (15913,[]), (15937,[]), (16057,[]), (16127,[]), (16223,[]), (16273,[]),
  (16319,[]), (16339,[]), (16369,[]), (16487,[]), (16603,[]), (16631,[]),
  (16633,[]), (16651,[]), (16657,[]), (16661,[]), (16703,[]), (16729,[]),
  (16747,[]), (16823,[]), (16843,[]), (16901,[]), (16921,[]), (16963,[]),
  (16993,[]), (17011,[]), (17107,[]), (17117,[]), (17137,[]), (17203,[]),
  (17207,[]), (17257,[]), (17299,[]), (17327,[]), (17351,[]), (17377,[]),
  (17449,[]), (17471,[]), (17477,[]), (17497,[]), (17539,[]), (17569,[]),
  (17659,[]), (17669,[]), (17683,[]), (17707,[]), (17713,[]), (17761,[]),
  (17783,[]), (17789,[]), (17837,[]), (17851,[]), (17909,[]), (17929,[]),
  (17971,[]), (17977,[]), (18047,[]), (18049,[]), (18077,[]), (18119,[]),
  (18121,[]), (18149,[]), (18169,[]), (18191,[]), (18211,[]), (18269,[]),
  (18287,[]), (18289,[]), (18307,[]), (18311,[]), (18313,[]), (18341,[]),
  (18379,[]), (18427,[]), (18433,[]), (18451,[]), (18481,[]), (18523,[]),
  (18553,[]), (18671,[]), (18691,[]), (18701,[]), (18719,[]), (18743,[]),
  (18797,[]), (18839,[]), (18859,[]), (18911,[]), (18917,[]), (18959,[]),
  (19009,[]), (19031,[]), (19037,[]), (19051,[]), (19079,[]), (19157,[]),
  (19181,[]), (19219,[]), (19249,[]), (19319,[]), (19391,[]), (19417,[]),
  (19421,[]), (19441,[]), (19469,[]), (19483,[]), (19507,[]), (19531,[]),
  (19541,[]), (19559,[]), (19603,[])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem checked0 : check exps0 19681 0 table0 sieve = true := by
  decide +kernel

private def exps1 : List ℕ := [6, 18, 42, 54]

set_option maxRecDepth 8000 in
private def table1 : List Row := [
  (5,[]), (19,[191, 457, 571, 647, 1103, 1483, 1559, 1901, 2281, 2357, 2851, 2927, 3307, 4219, 4561, 4637, 4751, 6043, 6841, 6917, 7297, 7411, 7487, 7753, 7829, 7867, 8209, 8741, 8779, 9311, 9767, 10223, 11059, 11933, 11971, 12503, 12959, 13339, 13681, 13757, 14251, 14327, 14593, 14669, 14783, 15581, 15619, 16417, 16493, 16607, 16987, 17443, 17519]), (23,[47, 139, 461, 599, 691, 1013, 1151, 1657, 2347, 3221, 3313, 3359, 3911, 4003, 4463, 4877, 4969, 5107, 5521, 5659, 5981, 6073, 6211, 6763, 7177, 8419, 8971, 9293, 9431, 10627, 10949, 11087, 11593, 11731, 12697, 12743, 13249, 13709, 14813, 14951, 16561, 16699, 17021, 17159, 17573]), (29,[523, 1277, 1973, 2089, 3191, 4177, 4583, 5279, 5569, 6091, 6961, 7541, 8179, 8237, 8353, 8933, 9049, 9629, 10151, 10267, 10847, 11717, 11833, 12239, 12413, 13109, 13921, 15139, 15313, 17401]), (53,[743, 1061, 2333, 3499, 6361, 7103, 8693, 9859, 10177, 11131, 12721, 13463, 13781, 14947, 15053, 16007, 17491, 17597]), (67,[269, 1609, 1877, 2011, 3217, 5227, 6701, 8443, 9649, 11257, 11927, 13267, 14741, 16349]),
  (71,[1847, 2131, 5113, 6959, 7243, 8521, 8663, 9941, 10651, 12071, 13633, 17041, 17183, 17467]), (73,[293, 1607, 1753, 3067, 3797, 6571, 6863, 8761, 10513, 11827, 12119, 15331, 16061]), (97,[]), (101,[4243, 6263, 6869, 9091, 9697, 15959, 16363]), (149,[]), (163,[653, 8803, 13367, 15649, 16301]),
  (167,[5011, 7349, 8017, 16033]), (173,[2423, 3461, 4153, 12457, 14879]), (193,[773, 10037, 12739]), (197,[3547, 4729, 8669, 13003, 13397, 16943]), (211,[2111, 10973, 15193]), (239,[479, 5737, 12907, 16253, 17209]),
  (241,[4339, 5303, 15907, 16871]), (263,[1579, 5261, 13151]), (283,[1699, 6793, 9623, 14717]), (307,[1229, 7369, 8597, 14737]), (311,[1867, 6221, 8087, 14929, 15551]), (313,[13147]),
  (317,[15217]), (331,[1987, 9931, 15889]), (337,[6067, 8089, 9437]), (359,[719, 10771, 15797]), (379,[10613]), (383,[11491]),
  (389,[9337, 16339, 17117]), (409,[1637, 8999, 9817]), (431,[863]), (433,[1733]), (499,[1997]), (503,[3019, 10061, 12073, 15091]),
  (509,[7127, 10181]), (547,[5471, 16411]), (557,[]), (577,[2309]), (601,[16829]), (619,[2477, 17333]),
  (643,[]), (673,[2693]), (677,[9479, 16249]), (701,[12619]), (739,[2957, 17737]), (769,[]),
  (787,[4723]), (797,[]), (811,[8111]), (821,[14779, 16421]), (839,[]), (859,[]),
  (883,[3533, 8831]), (887,[5323]), (907,[5443]), (911,[1823]), (937,[]), (941,[]),
  (983,[]), (1009,[]), (1031,[2063]), (1033,[4133]), (1051,[]), (1109,[15527]),
  (1123,[4493]), (1129,[4517]), (1153,[]), (1171,[7027]), (1181,[]), (1201,[]),
  (1223,[2447]), (1249,[]), (1291,[12911]), (1297,[5189]), (1301,[]), (1319,[]),
  (1321,[]), (1367,[]), (1373,[]), (1439,[2879]), (1459,[14591]), (1487,[8923]),
  (1489,[]), (1493,[]), (1511,[3023, 9067]), (1531,[9187]), (1583,[3167]), (1613,[]),
  (1627,[]), (1709,[]), (1723,[17231]), (1747,[17471]), (1777,[7109]), (1801,[]),
  (1871,[]), (1873,[]), (1949,[]), (1993,[]), (2017,[]), (2039,[]),
  (2069,[]), (2083,[]), (2087,[]), (2113,[]), (2137,[]), (2141,[]),
  (2161,[]), (2179,[]), (2203,[]), (2207,[]), (2213,[]), (2237,[]),
  (2251,[]), (2351,[]), (2371,[]), (2377,[]), (2381,[]), (2399,[]),
  (2467,[]), (2473,[]), (2521,[]), (2539,[]), (2543,[]), (2549,[]),
  (2591,[]), (2593,[]), (2617,[]), (2621,[]), (2659,[]), (2663,[]),
  (2683,[]), (2687,[]), (2689,[]), (2707,[]), (2711,[]), (2713,[]),
  (2731,[]), (2741,[]), (2789,[]), (2803,[]), (2833,[]), (2837,[]),
  (2857,[]), (2861,[]), (2903,[]), (2909,[]), (2953,[]), (2971,[]),
  (2999,[]), (3001,[]), (3049,[]), (3119,[]), (3121,[]), (3163,[]),
  (3169,[]), (3187,[]), (3259,[]), (3331,[]), (3361,[]), (3389,[]),
  (3407,[]), (3413,[]), (3433,[]), (3457,[]), (3527,[]), (3529,[]),
  (3557,[]), (3571,[]), (3581,[]), (3623,[]), (3643,[]), (3671,[]),
  (3673,[]), (3677,[]), (3691,[]), (3697,[]), (3701,[]), (3719,[]),
  (3739,[]), (3767,[]), (3769,[]), (3793,[]), (3821,[]), (3863,[]),
  (3889,[]), (3907,[]), (3917,[]), (3931,[]), (3989,[]), (4007,[]),
  (4013,[]), (4027,[]), (4051,[]), (4057,[]), (4079,[]), (4099,[]),
  (4127,[]), (4129,[]), (4157,[]), (4201,[]), (4229,[]), (4253,[]),
  (4271,[]), (4273,[]), (4297,[]), (4349,[]), (4363,[]), (4373,[]),
  (4391,[]), (4397,[]), (4421,[]), (4441,[]), (4483,[]), (4507,[]),
  (4513,[]), (4603,[]), (4651,[]), (4657,[]), (4679,[]), (4703,[]),
  (4733,[]), (4799,[]), (4801,[]), (4871,[]), (4919,[]), (4943,[]),
  (4967,[]), (4973,[]), (4987,[]), (4993,[]), (5021,[]), (5039,[]),
  (5059,[]), (5087,[]), (5179,[]), (5209,[]), (5231,[]), (5233,[]),
  (5237,[]), (5281,[]), (5309,[]), (5333,[]), (5347,[]), (5351,[]),
  (5381,[]), (5399,[]), (5419,[]), (5449,[]), (5477,[]), (5501,[]),
  (5519,[]), (5563,[]), (5573,[]), (5591,[]), (5639,[]), (5641,[]),
  (5669,[]), (5683,[]), (5689,[]), (5693,[]), (5711,[]), (5717,[]),
  (5741,[]), (5779,[]), (5783,[]), (5807,[]), (5813,[]), (5827,[]),
  (5851,[]), (5857,[]), (5861,[]), (5879,[]), (5881,[]), (5903,[]),
  (5923,[]), (5927,[]), (5953,[]), (6029,[]), (6047,[]), (6053,[]),
  (6101,[]), (6121,[]), (6143,[]), (6163,[]), (6173,[]), (6197,[]),
  (6217,[]), (6269,[]), (6287,[]), (6311,[]), (6317,[]), (6337,[]),
  (6359,[]), (6379,[]), (6389,[]), (6427,[]), (6451,[]), (6481,[]),
  (6529,[]), (6547,[]), (6551,[]), (6553,[]), (6577,[]), (6581,[]),
  (6599,[]), (6619,[]), (6653,[]), (6673,[]), (6691,[]), (6719,[]),
  (6791,[]), (6883,[]), (6907,[]), (6911,[]), (6983,[]), (7013,[]),
  (7057,[]), (7079,[]), (7129,[]), (7151,[]), (7219,[]), (7229,[]),
  (7247,[]), (7253,[]), (7321,[]), (7393,[]), (7417,[]), (7459,[]),
  (7489,[]), (7507,[]), (7517,[]), (7537,[]), (7559,[]), (7561,[]),
  (7583,[]), (7589,[]), (7603,[]), (7607,[]), (7681,[]), (7699,[]),
  (7703,[]), (7723,[]), (7727,[]), (7757,[]), (7823,[]), (7853,[]),
  (7873,[]), (7877,[]), (7901,[]), (7919,[]), (7949,[]), (7963,[]),
  (7993,[]), (8011,[]), (8039,[]), (8059,[]), (8069,[]), (8093,[]),
  (8117,[]), (8161,[]), (8231,[]), (8233,[]), (8329,[]), (8377,[]),
  (8423,[]), (8429,[]), (8447,[]), (8467,[]), (8501,[]), (8539,[]),
  (8543,[]), (8563,[]), (8573,[]), (8641,[]), (8689,[]), (8707,[]),
  (8713,[]), (8731,[]), (8737,[]), (8783,[]), (8807,[]), (8837,[]),
  (8861,[]), (8929,[]), (8951,[]), (9001,[]), (9029,[]), (9043,[]),
  (9173,[]), (9221,[]), (9239,[]), (9241,[]), (9283,[]), (9341,[]),
  (9403,[]), (9413,[]), (9433,[]), (9461,[]), (9533,[]), (9547,[]),
  (9551,[]), (9601,[]), (9619,[]), (9643,[]), (9677,[]), (9719,[]),
  (9721,[]), (9739,[]), (9743,[]), (9749,[]), (9769,[]), (9787,[]),
  (9791,[]), (9811,[]), (9839,[]), (9883,[]), (9887,[]), (9907,[]),
  (10007,[]), (10009,[]), (10079,[]), (10099,[]), (10103,[]), (10133,[]),
  (10243,[]), (10247,[]), (10253,[]), (10271,[]), (10273,[]), (10301,[]),
  (10321,[]), (10343,[]), (10369,[]), (10391,[]), (10459,[]), (10463,[]),
  (10487,[]), (10531,[]), (10559,[]), (10589,[]), (10607,[]), (10631,[]),
  (10657,[]), (10709,[]), (10723,[]), (10729,[]), (10733,[]), (10753,[]),
  (10781,[]), (10799,[]), (10853,[]), (10867,[]), (10891,[]), (10939,[]),
  (10987,[]), (10993,[]), (11069,[]), (11083,[]), (11093,[]), (11113,[]),
  (11117,[]), (11159,[]), (11161,[]), (11213,[]), (11251,[]), (11261,[]),
  (11279,[]), (11299,[]), (11329,[]), (11351,[]), (11353,[]), (11399,[]),
  (11423,[]), (11443,[]), (11447,[]), (11467,[]), (11471,[]), (11497,[]),
  (11519,[]), (11549,[]), (11587,[]), (11597,[]), (11617,[]), (11621,[]),
  (11689,[]), (11779,[]), (11783,[]), (11789,[]), (11807,[]), (11813,[]),
  (11831,[]), (11903,[]), (11909,[]), (11923,[]), (11953,[]), (11981,[]),
  (12043,[]), (12049,[]), (12097,[]), (12101,[]), (12143,[]), (12149,[]),
  (12163,[]), (12197,[]), (12211,[]), (12241,[]), (12263,[]), (12269,[]),
  (12289,[]), (12379,[]), (12409,[]), (12433,[]), (12437,[]), (12451,[]),
  (12479,[]), (12527,[]), (12547,[]), (12553,[]), (12577,[]), (12601,[]),
  (12647,[]), (12653,[]), (12671,[]), (12763,[]), (12791,[]), (12821,[]),
  (12841,[]), (12889,[]), (12893,[]), (12917,[]), (12941,[]), (12979,[]),
  (12983,[]), (13007,[]), (13009,[]), (13033,[]), (13037,[]), (13099,[]),
  (13103,[]), (13127,[]), (13171,[]), (13177,[]), (13219,[]), (13229,[]),
  (13291,[]), (13297,[]), (13411,[]), (13417,[]), (13421,[]), (13441,[]),
  (13469,[]), (13487,[]), (13513,[]), (13537,[]), (13613,[]), (13627,[]),
  (13679,[]), (13723,[]), (13729,[]), (13751,[]), (13799,[]), (13829,[]),
  (13873,[]), (13877,[]), (13901,[]), (13963,[]), (13967,[]), (13997,[]),
  (14011,[]), (14083,[]), (14087,[]), (14107,[]), (14159,[]), (14207,[]),
  (14281,[]), (14303,[]), (14323,[]), (14347,[]), (14401,[]), (14419,[]),
  (14423,[]), (14447,[]), (14449,[]), (14519,[]), (14543,[]), (14549,[]),
  (14563,[]), (14621,[]), (14639,[]), (14683,[]), (14713,[]), (14731,[]),
  (14759,[]), (14827,[]), (14831,[]), (14851,[]), (14923,[]), (14957,[]),
  (15073,[]), (15077,[]), (15101,[]), (15121,[]), (15149,[]), (15173,[]),
  (15187,[]), (15241,[]), (15259,[]), (15263,[]), (15269,[]), (15287,[]),
  (15289,[]), (15307,[]), (15359,[]), (15361,[]), (15383,[]), (15413,[]),
  (15427,[]), (15451,[]), (15461,[]), (15601,[]), (15629,[]), (15643,[]),
  (15647,[]), (15667,[]), (15671,[]), (15739,[]), (15749,[]), (15767,[]),
  (15773,[]), (15787,[]), (15791,[]), (15817,[]), (15859,[]), (15887,[]),
  (15913,[]), (15937,[]), (16057,[]), (16103,[]), (16127,[]), (16223,[]),
  (16229,[]), (16267,[]), (16273,[]), (16319,[]), (16369,[]), (16487,[]),
  (16603,[]), (16631,[]), (16633,[]), (16651,[]), (16657,[]), (16661,[]),
  (16703,[]), (16729,[]), (16747,[]), (16823,[]), (16843,[]), (16901,[]),
  (16921,[]), (16963,[]), (16993,[]), (17011,[]), (17093,[]), (17107,[]),
  (17137,[]), (17189,[]), (17203,[]), (17207,[]), (17257,[]), (17299,[]),
  (17327,[]), (17351,[]), (17377,[]), (17419,[]), (17449,[]), (17477,[]),
  (17497,[]), (17539,[]), (17569,[]), (17659,[]), (17669,[]), (17683,[]),
  (17707,[]), (17713,[]), (17761,[])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem checked1 : check exps1 17783 43 table1 sieve = true := by
  decide +kernel

private def exps2 : List ℕ := [4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60, 64]

set_option maxRecDepth 8000 in
private def table2 : List Row := [
  (19,[]), (23,[]), (29,[]), (43,[]), (47,[]), (53,[]),
  (67,[]), (71,[]), (73,[]), (97,[]), (101,[]), (139,[]),
  (149,[]), (163,[]), (167,[]), (173,[]), (191,[]), (193,[]),
  (197,[]), (211,[]), (239,[]), (241,[]), (263,[]), (269,[]),
  (283,[]), (293,[]), (307,[]), (311,[]), (313,[]), (317,[]),
  (331,[]), (337,[]), (359,[]), (379,[]), (383,[]), (389,[]),
  (409,[]), (431,[]), (433,[]), (457,[]), (461,[]), (479,[]),
  (499,[]), (503,[]), (509,[]), (523,[]), (547,[]), (557,[]),
  (571,[]), (577,[]), (599,[]), (601,[]), (619,[]), (643,[]),
  (647,[]), (653,[]), (673,[]), (677,[]), (691,[]), (701,[]),
  (719,[]), (739,[]), (743,[]), (769,[]), (773,[]), (787,[]),
  (797,[]), (811,[]), (821,[]), (839,[]), (859,[]), (863,[]),
  (883,[]), (887,[]), (907,[]), (911,[]), (937,[]), (941,[]),
  (983,[]), (1009,[]), (1013,[]), (1031,[]), (1033,[]), (1051,[]),
  (1061,[]), (1103,[]), (1109,[]), (1123,[]), (1129,[]), (1151,[]),
  (1153,[]), (1171,[]), (1181,[]), (1201,[]), (1223,[]), (1229,[]),
  (1249,[]), (1277,[]), (1291,[]), (1297,[]), (1301,[]), (1319,[]),
  (1321,[]), (1367,[]), (1373,[]), (1439,[]), (1459,[]), (1483,[]),
  (1487,[]), (1489,[]), (1493,[]), (1511,[]), (1531,[]), (1559,[]),
  (1579,[]), (1583,[]), (1607,[]), (1609,[]), (1613,[]), (1627,[]),
  (1637,[]), (1657,[]), (1699,[]), (1709,[]), (1723,[]), (1733,[]),
  (1747,[]), (1753,[]), (1777,[]), (1801,[]), (1823,[]), (1847,[]),
  (1867,[]), (1871,[]), (1873,[]), (1877,[]), (1901,[]), (1949,[]),
  (1973,[]), (1987,[]), (1993,[]), (1997,[]), (2011,[]), (2017,[]),
  (2039,[]), (2063,[]), (2069,[]), (2083,[]), (2087,[]), (2089,[]),
  (2111,[]), (2113,[]), (2131,[]), (2137,[]), (2141,[]), (2161,[]),
  (2179,[]), (2203,[]), (2207,[]), (2213,[]), (2237,[]), (2251,[]),
  (2281,[]), (2309,[]), (2333,[]), (2347,[]), (2351,[]), (2357,[]),
  (2371,[]), (2377,[]), (2381,[]), (2399,[]), (2423,[]), (2447,[]),
  (2467,[]), (2473,[]), (2477,[]), (2521,[]), (2539,[]), (2543,[]),
  (2549,[]), (2591,[]), (2593,[]), (2617,[]), (2621,[]), (2659,[]),
  (2663,[]), (2683,[]), (2687,[]), (2689,[]), (2693,[]), (2707,[]),
  (2711,[]), (2713,[]), (2731,[]), (2741,[]), (2789,[]), (2803,[]),
  (2833,[]), (2837,[]), (2851,[]), (2857,[]), (2861,[]), (2879,[]),
  (2903,[]), (2909,[]), (2927,[]), (2953,[]), (2957,[]), (2971,[]),
  (2999,[]), (3001,[]), (3019,[]), (3023,[]), (3049,[]), (3067,[]),
  (3119,[]), (3121,[]), (3163,[]), (3167,[]), (3169,[]), (3187,[]),
  (3191,[]), (3217,[]), (3221,[]), (3259,[]), (3307,[]), (3313,[]),
  (3331,[]), (3359,[]), (3361,[]), (3389,[]), (3407,[]), (3413,[]),
  (3433,[]), (3457,[]), (3461,[]), (3499,[]), (3527,[]), (3529,[]),
  (3533,[]), (3547,[]), (3557,[]), (3571,[]), (3581,[]), (3623,[]),
  (3643,[]), (3671,[]), (3673,[]), (3677,[]), (3691,[]), (3697,[]),
  (3701,[]), (3719,[]), (3739,[]), (3767,[]), (3769,[]), (3793,[]),
  (3797,[]), (3821,[]), (3863,[]), (3889,[]), (3907,[]), (3911,[]),
  (3917,[]), (3931,[]), (3989,[]), (4003,[]), (4007,[]), (4013,[]),
  (4027,[]), (4051,[]), (4057,[]), (4079,[]), (4099,[]), (4127,[]),
  (4129,[]), (4133,[]), (4153,[]), (4157,[]), (4177,[]), (4201,[]),
  (4219,[]), (4229,[]), (4243,[]), (4253,[]), (4271,[]), (4273,[]),
  (4297,[]), (4339,[]), (4349,[]), (4363,[]), (4373,[]), (4391,[]),
  (4397,[]), (4421,[]), (4441,[]), (4463,[]), (4483,[]), (4493,[]),
  (4507,[]), (4513,[]), (4517,[]), (4561,[]), (4583,[]), (4603,[]),
  (4637,[]), (4651,[]), (4657,[]), (4679,[]), (4703,[]), (4723,[]),
  (4729,[]), (4733,[]), (4751,[]), (4799,[]), (4801,[]), (4871,[]),
  (4877,[]), (4919,[]), (4943,[]), (4967,[]), (4969,[]), (4973,[]),
  (4987,[]), (4993,[]), (5011,[]), (5021,[]), (5039,[]), (5059,[]),
  (5087,[]), (5107,[]), (5113,[]), (5179,[]), (5189,[]), (5209,[]),
  (5227,[]), (5231,[]), (5233,[]), (5237,[]), (5261,[]), (5279,[]),
  (5281,[]), (5303,[]), (5309,[]), (5323,[]), (5333,[]), (5347,[]),
  (5351,[]), (5381,[]), (5399,[]), (5419,[]), (5443,[]), (5449,[]),
  (5471,[]), (5477,[]), (5501,[]), (5519,[]), (5521,[]), (5563,[]),
  (5569,[]), (5573,[]), (5591,[]), (5639,[]), (5641,[]), (5659,[]),
  (5669,[]), (5683,[]), (5689,[]), (5693,[]), (5711,[]), (5717,[]),
  (5737,[]), (5741,[]), (5779,[]), (5783,[]), (5807,[]), (5813,[]),
  (5827,[]), (5851,[]), (5857,[]), (5861,[]), (5879,[]), (5881,[]),
  (5903,[]), (5923,[]), (5927,[]), (5953,[]), (5981,[]), (6029,[]),
  (6043,[]), (6047,[]), (6053,[]), (6067,[]), (6073,[]), (6091,[]),
  (6101,[]), (6121,[]), (6143,[]), (6163,[]), (6173,[]), (6197,[]),
  (6211,[]), (6217,[]), (6221,[]), (6263,[]), (6269,[]), (6287,[]),
  (6311,[]), (6317,[]), (6337,[]), (6359,[]), (6361,[]), (6379,[]),
  (6389,[]), (6427,[]), (6451,[]), (6481,[]), (6529,[]), (6547,[]),
  (6551,[]), (6553,[]), (6571,[]), (6577,[]), (6581,[]), (6599,[]),
  (6619,[]), (6653,[]), (6673,[]), (6691,[]), (6701,[]), (6719,[]),
  (6763,[]), (6791,[]), (6793,[]), (6841,[]), (6863,[]), (6869,[]),
  (6883,[]), (6907,[]), (6911,[]), (6917,[]), (6959,[]), (6961,[]),
  (6983,[]), (7013,[]), (7027,[]), (7057,[]), (7079,[]), (7103,[]),
  (7109,[]), (7127,[]), (7129,[]), (7151,[]), (7177,[]), (7219,[]),
  (7229,[]), (7243,[]), (7247,[]), (7253,[]), (7297,[]), (7321,[]),
  (7349,[]), (7369,[]), (7393,[]), (7411,[]), (7417,[]), (7459,[]),
  (7487,[]), (7489,[]), (7507,[]), (7517,[]), (7537,[]), (7541,[]),
  (7559,[]), (7561,[]), (7583,[]), (7589,[]), (7603,[]), (7607,[]),
  (7681,[]), (7699,[]), (7703,[]), (7723,[]), (7727,[]), (7753,[]),
  (7757,[]), (7823,[]), (7829,[]), (7853,[]), (7867,[]), (7873,[]),
  (7877,[]), (7901,[]), (7919,[]), (7949,[]), (7963,[]), (7993,[]),
  (8011,[]), (8017,[]), (8039,[]), (8059,[]), (8069,[]), (8087,[]),
  (8089,[]), (8093,[]), (8111,[]), (8117,[]), (8161,[]), (8179,[]),
  (8209,[]), (8231,[]), (8233,[]), (8237,[]), (8329,[]), (8353,[]),
  (8377,[]), (8419,[]), (8423,[]), (8429,[]), (8443,[]), (8447,[]),
  (8467,[]), (8501,[]), (8521,[]), (8539,[]), (8543,[]), (8563,[]),
  (8573,[]), (8597,[]), (8641,[]), (8663,[]), (8669,[]), (8689,[]),
  (8693,[]), (8707,[]), (8713,[]), (8731,[]), (8737,[]), (8741,[]),
  (8761,[]), (8779,[]), (8783,[]), (8803,[]), (8807,[]), (8831,[]),
  (8837,[]), (8861,[]), (8923,[]), (8929,[]), (8933,[]), (8951,[]),
  (8971,[]), (8999,[]), (9001,[]), (9029,[]), (9043,[]), (9049,[]),
  (9067,[]), (9091,[]), (9173,[]), (9187,[]), (9221,[]), (9239,[]),
  (9241,[]), (9283,[]), (9293,[]), (9311,[]), (9337,[]), (9341,[]),
  (9403,[]), (9413,[]), (9431,[]), (9433,[]), (9437,[]), (9461,[]),
  (9479,[]), (9533,[]), (9547,[]), (9551,[]), (9601,[]), (9619,[]),
  (9623,[]), (9629,[]), (9643,[]), (9649,[]), (9677,[]), (9697,[]),
  (9719,[]), (9721,[]), (9739,[]), (9743,[]), (9749,[]), (9767,[]),
  (9769,[]), (9787,[]), (9791,[]), (9811,[]), (9817,[]), (9839,[]),
  (9859,[]), (9883,[]), (9887,[]), (9907,[]), (9931,[]), (9941,[]),
  (10007,[]), (10009,[]), (10037,[]), (10061,[]), (10079,[]), (10099,[]),
  (10103,[]), (10133,[]), (10151,[]), (10177,[]), (10181,[]), (10223,[]),
  (10243,[]), (10247,[]), (10253,[]), (10267,[]), (10271,[]), (10273,[]),
  (10301,[]), (10321,[]), (10343,[]), (10369,[]), (10391,[]), (10459,[]),
  (10463,[]), (10487,[]), (10513,[]), (10531,[]), (10559,[]), (10589,[]),
  (10607,[]), (10613,[]), (10627,[]), (10631,[]), (10651,[]), (10657,[]),
  (10709,[]), (10723,[]), (10729,[]), (10733,[]), (10753,[]), (10771,[]),
  (10781,[]), (10799,[]), (10847,[]), (10853,[]), (10867,[]), (10891,[]),
  (10939,[]), (10949,[]), (10973,[]), (10987,[]), (10993,[]), (11059,[]),
  (11069,[]), (11083,[]), (11087,[]), (11093,[]), (11113,[]), (11117,[]),
  (11131,[]), (11159,[]), (11161,[]), (11213,[]), (11251,[]), (11257,[]),
  (11261,[]), (11279,[]), (11299,[]), (11329,[]), (11351,[]), (11353,[]),
  (11399,[]), (11423,[]), (11443,[]), (11447,[]), (11467,[]), (11471,[]),
  (11491,[]), (11497,[]), (11519,[]), (11549,[]), (11587,[]), (11593,[]),
  (11597,[]), (11617,[]), (11621,[]), (11689,[]), (11717,[]), (11731,[]),
  (11779,[]), (11783,[]), (11789,[]), (11807,[]), (11813,[]), (11827,[]),
  (11831,[]), (11833,[]), (11903,[]), (11909,[]), (11923,[]), (11927,[]),
  (11933,[]), (11953,[]), (11971,[]), (11981,[]), (12043,[]), (12049,[])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem checked2 : check exps2 12071 5 table2 sieve = true := by
  decide +kernel

private def exps3 : List ℕ := [26, 34, 50, 58]

set_option maxRecDepth 8000 in
private def table3 : List Row := [
  (5,[]), (19,[191, 457, 571, 647, 1103, 1483, 1559, 1901, 2281, 2357, 2851, 2927, 3307, 4219, 4561, 4637, 4751, 6043]), (23,[47, 139, 461, 599, 691, 1013, 1151, 1657, 2347, 3221, 3313, 3359, 3911, 4003, 4463, 4877, 4969, 5107, 5521, 5659, 5981, 6073]), (29,[523, 1277, 1973, 2089, 3191, 4177, 4583, 5279, 5569, 6091]), (43,[]), (53,[743, 1061, 2333, 3499]),
  (67,[269, 1609, 1877, 2011, 3217, 5227]), (71,[1847, 2131, 5113]), (73,[293, 1607, 1753, 3067, 3797]), (97,[389, 1747, 4657]), (101,[4243]), (149,[]),
  (163,[]), (167,[]), (173,[]), (193,[]), (197,[]), (211,[]),
  (239,[]), (241,[]), (263,[]), (283,[]), (307,[]), (311,[]),
  (313,[]), (317,[]), (331,[]), (337,[]), (359,[]), (379,[]),
  (383,[]), (409,[]), (431,[]), (433,[]), (479,[]), (499,[]),
  (503,[]), (509,[]), (547,[]), (557,[]), (577,[]), (601,[]),
  (619,[]), (643,[]), (653,[]), (673,[]), (677,[]), (701,[]),
  (719,[]), (739,[]), (769,[]), (773,[]), (787,[]), (797,[]),
  (811,[]), (821,[]), (839,[]), (859,[]), (863,[]), (883,[]),
  (887,[]), (907,[]), (911,[]), (937,[]), (941,[]), (983,[]),
  (1009,[]), (1031,[]), (1033,[]), (1051,[]), (1109,[]), (1123,[]),
  (1129,[]), (1153,[]), (1171,[]), (1181,[]), (1201,[]), (1223,[]),
  (1229,[]), (1249,[]), (1291,[]), (1297,[]), (1301,[]), (1319,[]),
  (1321,[]), (1367,[]), (1373,[]), (1439,[]), (1459,[]), (1487,[]),
  (1489,[]), (1493,[]), (1511,[]), (1531,[]), (1579,[]), (1583,[]),
  (1613,[]), (1627,[]), (1637,[]), (1699,[]), (1709,[]), (1723,[]),
  (1733,[]), (1777,[]), (1801,[]), (1823,[]), (1867,[]), (1871,[]),
  (1873,[]), (1949,[]), (1987,[]), (1993,[]), (1997,[]), (2017,[]),
  (2039,[]), (2063,[]), (2069,[]), (2083,[]), (2087,[]), (2111,[]),
  (2113,[]), (2137,[]), (2141,[]), (2161,[]), (2179,[]), (2203,[]),
  (2207,[]), (2213,[]), (2237,[]), (2251,[]), (2309,[]), (2351,[]),
  (2371,[]), (2377,[]), (2381,[]), (2399,[]), (2423,[]), (2447,[]),
  (2467,[]), (2473,[]), (2477,[]), (2521,[]), (2539,[]), (2543,[]),
  (2549,[]), (2591,[]), (2593,[]), (2617,[]), (2621,[]), (2659,[]),
  (2663,[]), (2683,[]), (2687,[]), (2689,[]), (2693,[]), (2707,[]),
  (2711,[]), (2713,[]), (2731,[]), (2741,[]), (2789,[]), (2803,[]),
  (2833,[]), (2837,[]), (2857,[]), (2861,[]), (2879,[]), (2903,[]),
  (2909,[]), (2953,[]), (2957,[]), (2971,[]), (2999,[]), (3001,[]),
  (3019,[]), (3023,[]), (3049,[]), (3119,[]), (3121,[]), (3163,[]),
  (3167,[]), (3169,[]), (3187,[]), (3259,[]), (3331,[]), (3361,[]),
  (3389,[]), (3407,[]), (3413,[]), (3433,[]), (3457,[]), (3461,[]),
  (3527,[]), (3529,[]), (3533,[]), (3547,[]), (3557,[]), (3571,[]),
  (3581,[]), (3623,[]), (3643,[]), (3671,[]), (3673,[]), (3677,[]),
  (3691,[]), (3697,[]), (3701,[]), (3719,[]), (3739,[]), (3767,[]),
  (3769,[]), (3793,[]), (3821,[]), (3863,[]), (3889,[]), (3907,[]),
  (3917,[]), (3931,[]), (3989,[]), (4007,[]), (4013,[]), (4027,[]),
  (4051,[]), (4057,[]), (4079,[]), (4099,[]), (4127,[]), (4129,[]),
  (4133,[]), (4153,[]), (4157,[]), (4201,[]), (4229,[]), (4253,[]),
  (4271,[]), (4273,[]), (4297,[]), (4339,[]), (4349,[]), (4363,[]),
  (4373,[]), (4391,[]), (4397,[]), (4421,[]), (4441,[]), (4483,[]),
  (4493,[]), (4507,[]), (4513,[]), (4517,[]), (4603,[]), (4651,[]),
  (4679,[]), (4703,[]), (4723,[]), (4729,[]), (4733,[]), (4799,[]),
  (4801,[]), (4871,[]), (4919,[]), (4943,[]), (4967,[]), (4973,[]),
  (4987,[]), (4993,[]), (5011,[]), (5021,[]), (5039,[]), (5059,[]),
  (5087,[]), (5179,[]), (5189,[]), (5209,[]), (5231,[]), (5233,[]),
  (5237,[]), (5261,[]), (5281,[]), (5303,[]), (5309,[]), (5323,[]),
  (5333,[]), (5347,[]), (5351,[]), (5381,[]), (5399,[]), (5419,[]),
  (5443,[]), (5449,[]), (5471,[]), (5477,[]), (5501,[]), (5519,[]),
  (5563,[]), (5573,[]), (5591,[]), (5639,[]), (5641,[]), (5669,[]),
  (5683,[]), (5689,[]), (5693,[]), (5711,[]), (5717,[]), (5737,[]),
  (5741,[]), (5779,[]), (5783,[]), (5807,[]), (5813,[]), (5827,[]),
  (5851,[]), (5857,[]), (5861,[]), (5879,[]), (5881,[]), (5903,[]),
  (5923,[]), (5927,[]), (5953,[]), (6029,[]), (6047,[]), (6053,[]),
  (6067,[]), (6101,[]), (6121,[]), (6143,[])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem checked3 : check exps3 6163 0 table3 sieve = true := by
  decide +kernel

private def exps4 : List ℕ := [30]

set_option maxRecDepth 8000 in
private def table4 : List Row := [
  (5,[]), (19,[]), (23,[47, 139, 461, 599, 691, 1013, 1151, 1657, 2347, 3221, 3313, 3359, 3911, 4003, 4463, 4877, 4969, 5107]), (29,[523, 1103, 1277, 1973, 2089, 3191, 3307, 4177, 4583]), (43,[173, 431, 1033, 1291, 2237, 3527, 4129]), (53,[743, 1061, 2333, 3499]),
  (67,[269, 1609, 1877, 2011, 3217]), (71,[1847, 2131, 5113]), (73,[293, 1607, 1753, 3067, 3797]), (97,[]), (101,[]), (149,[]),
  (163,[]), (167,[]), (191,[]), (193,[]), (197,[]), (211,[]),
  (239,[]), (241,[]), (263,[]), (283,[]), (307,[]), (311,[]),
  (313,[]), (317,[]), (331,[]), (337,[]), (359,[]), (379,[]),
  (383,[]), (389,[]), (409,[]), (433,[]), (457,[]), (479,[]),
  (499,[]), (503,[]), (509,[]), (547,[]), (557,[]), (571,[]),
  (577,[]), (601,[]), (619,[]), (643,[]), (647,[]), (653,[]),
  (673,[]), (677,[]), (701,[]), (719,[]), (739,[]), (769,[]),
  (773,[]), (787,[]), (797,[]), (811,[]), (821,[]), (839,[]),
  (859,[]), (863,[]), (883,[]), (887,[]), (907,[]), (911,[]),
  (937,[]), (941,[]), (983,[]), (1009,[]), (1031,[]), (1051,[]),
  (1109,[]), (1123,[]), (1129,[]), (1153,[]), (1171,[]), (1181,[]),
  (1201,[]), (1223,[]), (1229,[]), (1249,[]), (1297,[]), (1301,[]),
  (1319,[]), (1321,[]), (1367,[]), (1373,[]), (1439,[]), (1459,[]),
  (1483,[]), (1487,[]), (1489,[]), (1493,[]), (1511,[]), (1531,[]),
  (1559,[]), (1579,[]), (1583,[]), (1613,[]), (1627,[]), (1637,[]),
  (1699,[]), (1709,[]), (1723,[]), (1733,[]), (1747,[]), (1777,[]),
  (1801,[]), (1823,[]), (1867,[]), (1871,[]), (1873,[]), (1901,[]),
  (1949,[]), (1987,[]), (1993,[]), (1997,[]), (2017,[]), (2039,[]),
  (2063,[]), (2069,[]), (2083,[]), (2087,[]), (2111,[]), (2113,[]),
  (2137,[]), (2141,[]), (2161,[]), (2179,[]), (2203,[]), (2207,[]),
  (2213,[]), (2251,[]), (2281,[]), (2309,[]), (2351,[]), (2357,[]),
  (2371,[]), (2377,[]), (2381,[]), (2399,[]), (2423,[]), (2447,[]),
  (2467,[]), (2473,[]), (2477,[]), (2521,[]), (2539,[]), (2543,[]),
  (2549,[]), (2591,[]), (2593,[]), (2617,[]), (2621,[]), (2659,[]),
  (2663,[]), (2683,[]), (2687,[]), (2689,[]), (2693,[]), (2707,[]),
  (2711,[]), (2713,[]), (2731,[]), (2741,[]), (2789,[]), (2803,[]),
  (2833,[]), (2837,[]), (2851,[]), (2857,[]), (2861,[]), (2879,[]),
  (2903,[]), (2909,[]), (2927,[]), (2953,[]), (2957,[]), (2971,[]),
  (2999,[]), (3001,[]), (3019,[]), (3023,[]), (3049,[]), (3119,[]),
  (3121,[]), (3163,[]), (3167,[]), (3169,[]), (3187,[]), (3259,[]),
  (3331,[]), (3361,[]), (3389,[]), (3407,[]), (3413,[]), (3433,[]),
  (3457,[]), (3461,[]), (3529,[]), (3533,[]), (3547,[]), (3557,[]),
  (3571,[]), (3581,[]), (3623,[]), (3643,[]), (3671,[]), (3673,[]),
  (3677,[]), (3691,[]), (3697,[]), (3701,[]), (3719,[]), (3739,[]),
  (3767,[]), (3769,[]), (3793,[]), (3821,[]), (3863,[]), (3889,[]),
  (3907,[]), (3917,[]), (3931,[]), (3989,[]), (4007,[]), (4013,[]),
  (4027,[]), (4051,[]), (4057,[]), (4079,[]), (4099,[]), (4127,[]),
  (4133,[]), (4153,[]), (4157,[]), (4201,[]), (4219,[]), (4229,[]),
  (4243,[]), (4253,[]), (4271,[]), (4273,[]), (4297,[]), (4339,[]),
  (4349,[]), (4363,[]), (4373,[]), (4391,[]), (4397,[]), (4421,[]),
  (4441,[]), (4483,[]), (4493,[]), (4507,[]), (4513,[]), (4517,[]),
  (4561,[]), (4603,[]), (4637,[]), (4651,[]), (4657,[]), (4679,[]),
  (4703,[]), (4723,[]), (4729,[]), (4733,[]), (4751,[]), (4799,[]),
  (4801,[]), (4871,[]), (4919,[]), (4943,[]), (4967,[]), (4973,[]),
  (4987,[]), (4993,[]), (5011,[]), (5021,[]), (5039,[]), (5059,[]),
  (5087,[]), (5179,[])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem checked4 : check exps4 5189 0 table4 sieve = true := by
  decide +kernel

private def exps5 : List ℕ := [38]

set_option maxRecDepth 8000 in
private def table5 : List Row := [
  (5,[]), (19,[191, 457, 571, 647, 1103, 1483, 1559, 1901, 2281, 2357, 2851, 2927, 3307]), (23,[]), (29,[523, 1277, 1973, 2089, 3191, 4003]), (43,[173, 431, 1033, 1291, 2237, 3527]), (47,[283, 941, 1129, 1223, 2069, 2351, 2539]),
  (53,[743, 1061, 2333, 3499]), (67,[269, 1609, 1877, 2011, 3217]), (71,[1847, 2131]), (73,[293, 1607, 1753, 3067, 3359, 3797]), (97,[]), (101,[]),
  (139,[]), (149,[]), (163,[]), (167,[]), (193,[]), (197,[]),
  (211,[]), (239,[]), (241,[]), (263,[]), (307,[]), (311,[]),
  (313,[]), (317,[]), (331,[]), (337,[]), (359,[]), (379,[]),
  (383,[]), (389,[]), (409,[]), (433,[]), (461,[]), (479,[]),
  (499,[]), (503,[]), (509,[]), (547,[]), (557,[]), (577,[]),
  (599,[]), (601,[]), (619,[]), (643,[]), (653,[]), (673,[]),
  (677,[]), (691,[]), (701,[]), (719,[]), (739,[]), (769,[]),
  (773,[]), (787,[]), (797,[]), (811,[]), (821,[]), (839,[]),
  (859,[]), (863,[]), (883,[]), (887,[]), (907,[]), (911,[]),
  (937,[]), (983,[]), (1009,[]), (1013,[]), (1031,[]), (1051,[]),
  (1109,[]), (1123,[]), (1151,[]), (1153,[]), (1171,[]), (1181,[]),
  (1201,[]), (1229,[]), (1249,[]), (1297,[]), (1301,[]), (1319,[]),
  (1321,[]), (1367,[]), (1373,[]), (1439,[]), (1459,[]), (1487,[]),
  (1489,[]), (1493,[]), (1511,[]), (1531,[]), (1579,[]), (1583,[]),
  (1613,[]), (1627,[]), (1637,[]), (1657,[]), (1699,[]), (1709,[]),
  (1723,[]), (1733,[]), (1747,[]), (1777,[]), (1801,[]), (1823,[]),
  (1867,[]), (1871,[]), (1873,[]), (1949,[]), (1987,[]), (1993,[]),
  (1997,[]), (2017,[]), (2039,[]), (2063,[]), (2083,[]), (2087,[]),
  (2111,[]), (2113,[]), (2137,[]), (2141,[]), (2161,[]), (2179,[]),
  (2203,[]), (2207,[]), (2213,[]), (2251,[]), (2309,[]), (2347,[]),
  (2371,[]), (2377,[]), (2381,[]), (2399,[]), (2423,[]), (2447,[]),
  (2467,[]), (2473,[]), (2477,[]), (2521,[]), (2543,[]), (2549,[]),
  (2591,[]), (2593,[]), (2617,[]), (2621,[]), (2659,[]), (2663,[]),
  (2683,[]), (2687,[]), (2689,[]), (2693,[]), (2707,[]), (2711,[]),
  (2713,[]), (2731,[]), (2741,[]), (2789,[]), (2803,[]), (2833,[]),
  (2837,[]), (2857,[]), (2861,[]), (2879,[]), (2903,[]), (2909,[]),
  (2953,[]), (2957,[]), (2971,[]), (2999,[]), (3001,[]), (3019,[]),
  (3023,[]), (3049,[]), (3119,[]), (3121,[]), (3163,[]), (3167,[]),
  (3169,[]), (3187,[]), (3221,[]), (3259,[]), (3313,[]), (3331,[]),
  (3361,[]), (3389,[]), (3407,[]), (3413,[]), (3433,[]), (3457,[]),
  (3461,[]), (3529,[]), (3533,[]), (3547,[]), (3557,[]), (3571,[]),
  (3581,[]), (3623,[]), (3643,[]), (3671,[]), (3673,[]), (3677,[]),
  (3691,[]), (3697,[]), (3701,[]), (3719,[]), (3739,[]), (3767,[]),
  (3769,[]), (3793,[]), (3821,[]), (3863,[]), (3889,[]), (3907,[]),
  (3911,[]), (3917,[]), (3931,[]), (3989,[]), (4007,[]), (4013,[]),
  (4027,[]), (4051,[])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem checked5 : check exps5 4057 0 table5 sieve = true := by
  decide +kernel

/- Beyond 64, cardinality alone suffices. -/
private def late : List Row := [
  (5,[]),(19,[]),(23,[]),(29,[]),(43,[]),(47,[]),(53,[]),(67,[]),
  (71,[]),(73,[]),(97,[]),(101,[]),(139,[]),(149,[]),(163,[]),(167,[]),
  (173,[]),(191,[]),(193,[]),(197,[]),(211,[]),(239,[]),(241,[]),(263,[]),
  (269,[]),(283,[]),(293,[]),(307,[]),(311,[]),(313,[]),(317,[]),(331,[]),
  (337,[]),(359,[]),(379,[]),(383,[]),(389,[]),(409,[]),(431,[]),(433,[]),
  (457,[]),(461,[]),(479,[]),(499,[]),(503,[]),(509,[]),(523,[]),(547,[]),
  (557,[]),(571,[]),(577,[]),(599,[]),(601,[]),(619,[]),(643,[]),(647,[]),
  (653,[]),(673,[]),(677,[]),(691,[]),(701,[]),(719,[]),(739,[]),(743,[]),
  (769,[]),(773,[]),(787,[]),(797,[]),(811,[]),(821,[]),(839,[]),(859,[]),
  (863,[]),(883,[]),(887,[]),(907,[]),(911,[]),(937,[]),(941,[]),(983,[]),
  (1009,[]),(1013,[]),(1031,[]),(1033,[]),(1051,[]),(1061,[]),(1103,[]),(1109,[]),
  (1123,[]),(1129,[]),(1151,[]),(1153,[]),(1171,[]),(1181,[]),(1201,[]),(1223,[]),
  (1229,[]),(1249,[]),(1277,[]),(1291,[]),(1297,[]),(1301,[]),(1319,[]),(1321,[]),
  (1367,[]),(1373,[]),(1439,[]),(1459,[]),(1483,[]),(1487,[]),(1489,[]),(1493,[]),
  (1511,[]),(1531,[]),(1559,[]),(1579,[]),(1583,[]),(1607,[]),(1609,[]),(1613,[]),
  (1627,[]),(1637,[]),(1657,[]),(1699,[]),(1709,[]),(1723,[]),(1733,[]),(1747,[]),
  (1753,[])]

private theorem plainRows : late.all (fun a => a.2.isEmpty) = true ∧ check [66] 1777 0 late sieve = true := by
  decide +kernel

private theorem largeTable (e : ℕ) (he : 66 ≤ e) :
    check [e] 1777 0 late sieve = true := by
  obtain ⟨empty, h⟩ := plainRows
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_singleton,
    forall_eq, decide_eq_true_eq] at h ⊢
  refine ⟨⟨⟨?_, h.1.1.2⟩, h.1.2⟩, ?_⟩
  · intro a ha
    have hv := h.1.1.1 a ha
    have hnil : a.2 = [] := List.isEmpty_iff.mp (List.all_eq_true.mp empty a ha)
    simpa only [valid, hnil, List.isEmpty_nil, Bool.true_or] using hv
  · refine h.2.imp_right (fun hl => hl.trans (Nat.mul_le_mul_left 2 ?_))
    apply Nat.pow_le_pow_right _ he
    decide +kernel

private theorem choices (e : ℕ) (he : Even e) (hl : 2 ≤ e) (hu : e ≤ 64) :
    e ∈ exps0 ∨ (e ∈ exps1 ∧ 6 ∣ e) ∨ (e ∈ exps2 ∧ 4 ∣ e) ∨
    e ∈ exps3 ∨ e ∈ exps4 ∨ e ∈ exps5 := by
  have cases : ∀ a : Fin 33, 2 ≤ a.val + a.val →
      a.val + a.val ∈ exps0 ∨ (a.val + a.val ∈ exps1 ∧ 6 ∣ a.val + a.val) ∨
      (a.val + a.val ∈ exps2 ∧ 4 ∣ a.val + a.val) ∨ a.val + a.val ∈ exps3 ∨
      a.val + a.val ∈ exps4 ∨ a.val + a.val ∈ exps5 := by decide +kernel
  obtain ⟨a,rfl⟩ := he
  exact cases ⟨a,by omega⟩ hl

private theorem estimate
    (hThree : ∀ {p : ℕ}, p.Prime → p ≠ 2 → p ≠ 3 →
      (IsSquare (3 : ZMod p) ↔ p%12 = 1 ∨ p%12 = 11))
    {e : ℕ} {S : Finset ℕ} (he : Even e) (h2 : 2 ≤ e)
    (hs : Admissible e S) (hedge : edges e S)
    (prodLim : (∏ p ∈ S, p) < upper * 19681) (sizeLim : 2 * (2^S.card - 1)^e < upper * 19681) :
    (∏ p ∈ S, p) * lower ≤ upper * (∏ p ∈ S, (p-1)) := by
  have hcover : ∀ p ∈ S, p < 19681 → sieve.testBit p = true := by
    intro p hp hb
    obtain ⟨hprime,h5,x,hx⟩ := hs p hp
    exact sieved _ hprime h5 hb (residues hThree hprime h5 he hx)
  have hzero : 0 ∉ S := by
    intro hz
    have := (hs 0 hz).2.1
    omega
  have run : ∀ {E : List ℕ} {B skip : ℕ} {rs : List Row}, e ∈ E → 2 ≤ B → B ≤ 19681 →
      check E B skip rs sieve = true → skip ∉ S →
      (∏ p ∈ S, p) * lower ≤ upper * (∏ p ∈ S, (p-1)) := by
    intro E B skip rs he' hb hb' hc hskip
    exact account_bound he' hb S (fun p hp => (hs p hp).1.two_le) hedge hc
      (fun p hp h => hcover p hp (lt_of_lt_of_le h hb')) hskip prodLim sizeLim
  by_cases h64 : e ≤ 64
  case neg =>
    have he' : 66 ≤ e := by obtain ⟨m,rfl⟩ := he; omega
    exact run (E := [e]) (by simp) (by decide) (by decide) (largeTable e he') hzero
  rcases choices e he h2 h64 with h|⟨h,d⟩|⟨h,d⟩|h|h|h
  · exact run h (by decide) (by decide) checked0 hzero
  · exact run h (by decide) (by decide) checked1 (forbidden hs d (by decide +kernel))
  · exact run h (by decide) (by decide) checked2 (forbidden hs d (by decide +kernel))
  · exact run h (by decide) (by decide) checked3 hzero
  · exact run h (by decide) (by decide) checked4 hzero
  · exact run h (by decide) (by decide) checked5 hzero

/- The first table is attained. The second coordinate of each pair certifies
   a square root of 3/2 for its prime. The gcd test below checks all edges
   simultaneously, since at exponent two only the prime 5 can have a child. -/
set_option maxRecDepth 8000 in
private def witnesses : List (ℕ × ℕ) := [
  (5,2),(19,7),(23,6),(29,4),(43,18),(53,9),(67,13),
  (71,26),(73,29),(97,27),(101,31),(149,15),(163,75),(167,69),
  (193,22),(197,10),(211,23),(239,11),(241,107),(263,50),(283,133),
  (307,48),(311,108),(313,28),(317,124),(331,120),(337,89),(359,67),
  (379,116),(383,24),(409,32),(433,57),(499,115),(503,104),(509,16),
  (547,37),(557,126),(577,38),(601,144),(619,297),(643,86),(673,314),
  (677,92),(701,287),(739,43),(769,271),(787,136),(797,20),(811,78),
  (821,355),(839,175),(859,202),(863,36),(883,47),(887,159),(907,146),
  (911,257),(937,242),(941,321),(983,192),(1009,87),(1031,336),(1051,387),
  (1109,490),(1123,53),(1129,419),(1153,93),(1171,201),(1181,276),(1201,309),
  (1223,416),(1249,435),(1297,570),(1301,564),(1319,477),(1321,629),(1367,214),
  (1373,364),(1439,323),(1459,634),(1487,418),(1489,324),(1493,293),(1511,614),
  (1531,149),(1583,747),(1613,142),(1627,278),(1709,352),(1723,476),(1777,640),
  (1801,808),(1871,328),(1873,899),(1949,889),(1993,170),(2017,123),(2039,969),
  (2069,456),(2083,471),(2113,270),(2137,633),(2141,845),(2161,628),(2179,565),
  (2203,1078),(2207,977),(2213,145),(2251,230),(2351,999),(2371,77),(2377,582),
  (2381,1096),(2399,60),(2423,796),(2467,1046),(2473,256),(2521,1217),(2539,138),
  (2543,405),(2549,609),(2591,735),(2593,1076),(2617,1197),(2621,1061),(2659,803),
  (2663,540),(2687,361),(2689,82),(2707,310),(2711,916),(2713,1024),(2731,199),
  (2741,397),(2789,1172),(2803,1375),(2833,274),(2837,1028),(2857,1312),(2861,941),
  (2903,66),(2909,1106),(2953,1013),(2971,486),(2999,549),(3001,764),(3049,329),
  (3119,342),(3121,153),(3163,1084),(3169,672),(3187,1134),(3259,790),(3331,339),
  (3361,983),(3389,1423),(3407,497),(3413,443),(3433,785),(3457,879),(3461,208),
  (3529,1145),(3557,1663),(3571,351),(3581,1647),(3623,716),(3643,1353),(3671,1238),
  (3673,1784),(3677,698),(3691,1351),(3697,909),(3701,518),(3719,1177),(3739,1035),
  (3767,217),(3769,1019),(3793,832),(3821,330),(3863,1862),(3889,580),(3907,1373),
  (3917,822),(3931,847),(3989,1778),(4007,1156),(4013,1263),(4027,1701),(4051,1143),
  (4057,1206),(4099,997),(4127,547),(4133,1942),(4153,739),(4157,1672),(4201,1034),
  (4229,46),(4253,394),(4271,1227),(4273,1786),(4297,599),(4349,886),(4363,224),
  (4373,81),(4391,1448),(4397,354),(4421,534),(4441,2002),(4483,2208),(4507,400),
  (4513,463),(4603,631),(4651,2155),(4679,919),(4733,319),(4801,1522),(4871,1055),
  (4919,846),(4943,326),(4967,1310),(4973,1641),(4987,843),(4993,487),(5021,1991),
  (5039,1596),(5059,2261),(5209,606),(5231,2005),(5233,645),(5237,2281),(5281,1616),
  (5309,1368),(5347,1865),(5351,1516),(5381,1811),(5399,90),(5449,380),(5477,972),
  (5501,1021),(5519,1983),(5563,865),(5573,1435),(5639,2151),(5641,286),(5669,2348),
  (5683,1010),(5689,536),(5693,2156),(5711,2771),(5717,830),(5741,2315),(5779,1726),
  (5783,2440),(5813,235),(5827,2480),(5851,1910),(5857,371),(5861,2072),(5879,1544),
  (5881,1615),(5903,2522),(5923,2923),(5927,411),(5953,122),(6029,1346),(6047,55),
  (6053,1618),(6101,1329),(6121,2641),(6143,96),(6163,2525),(6173,655),(6197,2490),
  (6217,1574),(6269,56),(6287,2930),(6311,1763),(6317,2024),(6337,2995),(6359,2346),
  (6379,2888),(6389,821),(6427,957),(6481,1190),(6529,1389),(6547,575),(6551,3185),
  (6553,128),(6577,1959),(6581,1872),(6599,2405),(6619,1690),(6653,1319),(6673,563),
  (6691,3141),(6719,740),(6883,3400),(6907,1863),(6911,2744),(6983,1195),(7013,1866),
  (7057,2062),(7079,638),(7129,2684),(7151,2284),(7219,3567),(7229,1962),(7253,3038),
  (7321,3290),(7393,2419),(7417,1549),(7459,844),(7489,237),(7507,137),(7517,998),
  (7537,3303),(7559,2609),(7561,1038),(7583,1342),(7589,308),(7603,3429),(7607,1162),
  (7681,3461),(7699,1080),(7703,2737),(7723,2528),(7757,1890),(7823,2162),(7853,3714),
  (7873,243),(7877,673),(7901,2938),(7919,3860),(7949,3540),(7963,2088),(7993,2167),
  (8011,928),(8039,317),(8059,3489),(8093,2953),(8117,3234),(8161,344),(8231,1338),
  (8233,3819),(8329,2986),(8377,2529),(8423,2786),(8447,65),(8467,252),(8501,2725),
  (8539,3326),(8563,1868),(8573,567),(8641,546),(8689,3963),(8707,3594),(8713,3856),
  (8737,3018),(8807,501),(8837,2606),(8861,756),(8929,1128),(8951,3006),(9001,2274),
  (9029,1248),(9043,1151),(9173,1821),(9221,3051),(9241,152),(9283,2690),(9337,1941),
  (9341,1765),(9403,4653),(9413,2299),(9433,1007),(9533,3753),(9551,2746),(9601,475),
  (9619,4219),(9643,4576),(9677,4648),(9721,2307),(9739,2392),(9749,1191),(9769,1020),
  (9787,904),(9791,2884),(9811,4343),(9883,1343),(9907,3531),(10007,4017),(10009,3498),
  (10099,2360),(10103,1157),(10243,521),(10247,2212),(10253,358),(10271,4469),(10273,4032),
  (10301,2632),(10343,1400),(10369,4404),(10391,590),(10459,3148),(10487,5129),(10531,3865),
  (10559,2137),(10589,1932),(10607,1276),(10631,3568),(10657,4906),(10709,2388),(10723,3407),
  (10733,1123),(10753,3639),(10781,2036),(10867,2094),(10891,4141),(10939,1736),(10987,4063),
  (10993,4735),(11069,2188),(11083,4015),(11093,129),(11113,1093),(11117,3814),(11161,5489),
  (11251,3961),(11261,5425),(11299,3379),(11329,2338),(11351,5233),(11399,1804),(11443,5668),
  (11467,4739),(11471,2618),(11497,3586),(11519,4493),(11549,76),(11587,4146),(11597,4379),
  (11617,4289),(11621,5552),(11689,1830),(11779,748),(11789,2489),(11831,3918),(11903,5234),
  (11909,4223),(11923,1344),(11953,2207),(11981,932),(12043,3837),(12049,3877),(12097,3908),
  (12101,1748),(12143,885),(12149,135),(12163,374),(12211,3292),(12241,303),(12263,4545),
  (12269,5920),(12289,4713),(12379,3216),(12409,2963),(12433,574),(12437,2254),(12451,1892),
  (12457,665),(12479,79),(12527,953),(12547,772),(12553,5221),(12577,2709),(12601,4566),
  (12647,1787),(12671,5096),(12763,6325),(12791,2174),(12821,349),(12841,4020),(12889,385),
  (12893,686),(12911,3033),(12917,4130),(12941,4971),(12979,312),(12983,5815),(13007,3492),
  (13009,5430),(13033,5478),(13099,4306),(13127,6255),(13171,2176),(13177,5973),(13229,2674),
  (13291,439),(13297,559),(13421,4501),(13441,2082),(13469,3211),(13487,2769),(13513,5765),
  (13537,4451),(13613,541),(13627,1577),(13679,3533),(13723,2605),(13729,5838),(13751,4556),
  (13799,2731),(13873,5276),(13877,2407),(13901,1817),(13963,1099),(13997,3202),(14011,1413),
  (14083,6327),(14087,2569),(14207,1588),(14281,7037),(14323,3228),(14401,5679),(14419,5926),
  (14423,4836),(14447,85),(14519,1387),(14543,4615),(14549,1607),(14563,6214),(14639,3074),
  (14683,3081),(14713,3115),(14731,6847),(14759,6219),(14827,6722),(14831,3411),(14851,6579),
  (14923,6726),(15073,1486),(15101,4084),(15121,7454),(15149,1048),(15187,6449),(15241,4755),
  (15263,6898),(15269,937),(15287,3256),(15289,1150),(15307,816),(15359,5247),(15361,5055),
  (15383,6360),(15413,3065),(15427,3180),(15451,4196),(15461,5183),(15601,3869),(15643,862),
  (15667,7361),(15671,6922),(15749,1289),(15767,6289),(15773,5950),(15787,2379),(15791,7755),
  (15817,6538),(15859,6952),(15887,7420),(15913,6641),(15937,4803),(16057,755),(16127,5226),
  (16223,156),(16273,7210),(16319,7263),(16339,3808),(16369,2868),(16487,6613),(16603,2181),
  (16631,6772),(16633,3770),(16651,5856),(16657,6509),(16661,6918),(16703,8207),(16729,1086),
  (16747,3126),(16823,1493),(16843,6288),(16901,5603),(16921,8034),(16963,765),(16993,357),
  (17011,1688),(17107,2873),(17117,6077),(17137,4317),(17203,4786),(17207,3027),(17257,3858),
  (17299,8153),(17327,4011),(17351,406),(17377,3375),(17449,680),(17471,6956),(17477,6030),
  (17497,940),(17539,5275),(17569,363),(17659,5504),(17669,94),(17683,8775),(17707,4070),
  (17713,3384),(17761,3728),(17783,6899),(17789,4690),(17837,7457),(17851,5048),(17909,7350),
  (17929,7992),(17971,6594),(17977,212),(18047,95),(18049,3155),(18077,7507),(18119,8909),
  (18121,6998),(18149,165),(18169,6366),(18191,1462),(18211,8529),(18269,2083),(18287,6368),
  (18289,5256),(18307,2107),(18311,1416),(18313,6033),(18341,2152),(18379,4817),(18427,1709),
  (18433,7737),(18451,372),(18481,4211),(18523,938),(18553,7719),(18671,7988),(18691,2366),
  (18701,1431),(18719,8672),(18743,3768),(18797,9133),(18839,3191),(18859,5463),(18911,8452),
  (18917,1986),(18959,8662),(19009,218),(19031,5635),(19037,1775),(19051,378),(19079,7273),
  (19157,5137),(19181,6361),(19219,826),(19249,4168),(19319,8129),(19391,3717),(19417,1170),
  (19421,4033),(19441,2640),(19469,3928),(19483,962),(19507,5605),(19531,6584),(19541,8637),
  (19559,8599),(19603,5743)]

private def centres := witnesses.map Prod.fst

private def ordered : ℕ → List ℕ → Bool
  | _, [] => true
  | n, q :: qs => decide (n < q) && ordered q qs

private theorem ordered_sound (l : List ℕ) (n : ℕ) (h : ordered n l = true) :
    (∀ r ∈ l, n < r) ∧ l.Nodup := by
  induction l generalizing n with
  | nil => simp
  | cons q t ih =>
    simp only [ordered, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hlt,hnd⟩ := ih q h.2
    refine ⟨?_,List.nodup_cons.mpr ⟨fun hh => lt_irrefl _ (hlt q hh),hnd⟩⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact h.1
    exact h.1.trans (hlt r hr)

private def primality (p : ℕ) : Bool :=
  if p ≤ 140 then decide p.Prime else
    decide (p < 141^2) && decide (p.gcd (Nat.factorial 140) = 1)

private theorem prime_of_check {p : ℕ} (h : primality p = true) : p.Prime := by
  by_cases hp : p ≤ 140
  · simpa [primality,hp] using h
  simp only [primality, if_neg hp, Bool.and_eq_true, decide_eq_true_eq] at h
  have hg : 140 < p.minFac := (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp h.2
  by_contra hn
  exact (not_le.mpr h.1) ((Nat.pow_le_pow_left hg 2).trans (Nat.minFac_sq_le_self (by omega) hn))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem certified :
    witnesses.all (fun z => primality z.1 && decide ((2*z.2^2) % z.1 = 3 % z.1)) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem numerical :
    ordered 4 centres = true ∧ centres.length = 681 ∧
    centres.prod = upper ∧ reduced centres = lower ∧
    Nat.Coprime (centres.filter (· != 5)).prod (reduced centres) ∧
    upper < 2*(246 * 10^2566) ∧ (2^681 - 1)^2 < (246 * 10^2566) ∧
    19999732688 * lower < 10^10 * upper ∧ 10^10 * upper < 19999732689 * lower := by
  decide +kernel

private theorem winners :
    Admissible 2 centres.toFinset ∧ edges 2 centres.toFinset ∧
    centres.toFinset.card = 681 ∧
    (∏ q ∈ centres.toFinset, q) = upper ∧
    (∏ q ∈ centres.toFinset, (q-1)) = lower := by
  obtain ⟨h0,h1,h2,h3,h4,_⟩ := numerical
  obtain ⟨h5,hnd⟩ := ordered_sound _ _ h0
  refine ⟨?_, ?_, (List.toFinset_card_of_nodup hnd).trans h1, ?_, ?_⟩
  · intro p hp
    have hmem := List.mem_toFinset.mp hp
    have hl : 5 ≤ p := h5 p hmem
    obtain ⟨⟨q,x⟩,hm,rfl⟩ := List.mem_map.mp hmem
    have hz := List.all_eq_true.mp certified (q,x) hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
    exact ⟨prime_of_check hz.1,hl,x,hz.2⟩
  · intro q hq r hr hd
    by_cases heq : q = 5
    · subst q
      decide +kernel
    have hq' := List.mem_toFinset.mp hq
    have hqdiv : q ∣ (centres.filter (· != 5)).prod :=
      List.dvd_prod (List.mem_filter.mpr ⟨hq',by simpa using heq⟩)
    have hrdiv : r-1 ∣ reduced centres :=
      List.dvd_prod (List.mem_map.mpr ⟨r,List.mem_toFinset.mp hr,rfl⟩)
    have h1q := (Nat.Coprime.of_dvd_left hqdiv h4).eq_one_of_dvd (hd.trans hrdiv)
    have := h5 q hq'
    omega
  · rw [List.prod_toFinset _ hnd]
    simpa using h2
  · rw [List.prod_toFinset _ hnd]
    exact h3

/-- The exact extremal ratio is achieved by 681 primes at exponent two.
    The comparison is stated by cross multiplication, with a certified
    decimal interval of width one part in ten billion. -/
theorem sharp_product :
    ∃ T : Finset ℕ, T.card = 681 ∧
      (∀ r ∈ T, Nat.Prime r ∧ 5 ≤ r ∧ ∃ x : ℕ, (2*x^2) % r = 3 % r) ∧
      (∀ q ∈ T, ∀ r ∈ T, q ∣ r-1 → 2*(3 : ZMod q)^(2-1 : ℕ) = 1) ∧
      (∏ q ∈ T, q) < 2*(246*10^2566) ∧ (2^T.card-1)^2 < 246*10^2566 ∧
      19999732688 * (∏ q ∈ T, (q-1)) < 10^10 * (∏ q ∈ T, q) ∧
      10^10 * (∏ q ∈ T, q) < 19999732689 * (∏ q ∈ T, (q-1)) ∧
      ∀ e : ℕ, Even e → 2 ≤ e →
      ∀ S : Finset ℕ, (∀ r ∈ S, r.Prime ∧ 5 ≤ r ∧ ∃ x : ℕ, (2*x^e) % r = 3 % r) →
      (∀ q ∈ S, ∀ r ∈ S, q ∣ r-1 → 2*(3 : ZMod q)^(e-1) = 1) →
      (∏ q ∈ S, q) < (∏ q ∈ T, q)*19681 →
      2*(2^S.card-1)^e < (∏ q ∈ T, q)*19681 →
      (∏ q ∈ S, q) * (∏ q ∈ T, (q-1)) ≤ (∏ q ∈ T, q) * (∏ q ∈ S, (q-1)) := by
  obtain ⟨hw,he,hc,hp,hd⟩ := winners
  obtain ⟨_,_,_,_,_,hpl,hcl,hh,hl⟩ := numerical
  refine ⟨centres.toFinset,hc,hw,he,?_,?_,?_,?_,?_⟩
  · rw [hp]
    exact hpl
  · rw [hc]
    exact hcl
  · rw [hd,hp]
    exact hh
  · rw [hd,hp]
    exact hl
  intro e he h2 S hs hedge hprod hsize
  rw [hp] at hprod hsize
  rw [hd,hp]
  exact estimate OMA.R_oeis_a067843_R1_H2_R1_H3_R3.isSquare_three_iff
    he h2 hs hedge hprod hsize

private def boundary := insert 19681 centres.toFinset

private theorem boundary_checks :
    ¬ 19681 ∣ upper ∧ ¬ 19681 ∣ lower ∧ Nat.gcd upper 19680 = 5 ∧
    2 * (19680 * lower) < upper * 19681 ∧
    2 * (2^682-1)^2 < upper * 19681 ∧
    2 * (246 * 10^2566) < upper * 19681 := by decide +kernel

private theorem next_prime : Nat.Prime 19681 ∧ 5 ≤ (19681:ℕ) ∧
    ∃ x : ℕ, (2*x^2)%19681 = 3%19681 :=
  ⟨prime_of_check (by decide +kernel), by decide, 9719, by decide +kernel⟩

private theorem five_ok : 2*(3 : ZMod 5)^(2-1 : ℕ) = 1 := by decide +kernel

private theorem insert_prime (T : Finset ℕ) (ha : Admissible 2 T) (hedges : edges 2 T)
    (hc : T.card = 681) (hp : (∏ q ∈ T, q) = upper) (hd : (∏ q ∈ T, (q-1)) = lower) :
    Admissible 2 (insert 19681 T) ∧ edges 2 (insert 19681 T) ∧
    (insert 19681 T : Finset ℕ).card = 682 ∧ (∏ q ∈ (insert 19681 T), q) = upper * 19681 ∧
    (∏ q ∈ (insert 19681 T), (q-1)) = 19680 * lower := by

  obtain ⟨hnew,hred,hg,_⟩ := boundary_checks
  have hqmul : ∀ q ∈ T, q ∣ upper := by
    intro q hq
    rw [← hp]
    exact Finset.dvd_prod_of_mem (fun u => u) hq
  have hn : 19681 ∉ T := fun h => hnew (hqmul _ h)
  have head : Admissible 2 (insert 19681 T) := by
    intro p hp'
    rcases Finset.mem_insert.mp hp' with rfl|h
    · exact next_prime
    exact ha p h
  refine ⟨head,?_,?_,?_,?_⟩
  · intro q hq r hr hdv
    rcases Finset.mem_insert.mp hq with rfl|hq'
    · rcases Finset.mem_insert.mp hr with rfl|hr'
      · exact False.elim ((by decide : ¬ (19681:ℕ) ∣ 19681 - 1) hdv)
      exfalso
      apply hred
      rw [← hd]
      exact hdv.trans (Finset.dvd_prod_of_mem (fun u => u-1) hr')
    rcases Finset.mem_insert.mp hr with rfl|hr'
    · have h5 : q ∣ 5 := hg ▸ Nat.dvd_gcd (hqmul q hq') (show q ∣ 19680 from hdv)
      have heq := (Nat.prime_dvd_prime_iff_eq (ha q hq').1 (by decide : Nat.Prime 5)).mp h5
      subst q
      exact five_ok
    exact hedges q hq' r hr' hdv
  · rw [Finset.card_insert_of_notMem hn, hc]
  · rw [Finset.prod_insert hn, hp, mul_comm]
  · rw [Finset.prod_insert hn, hd]

private theorem boundary_facts :
    Admissible 2 boundary ∧ edges 2 boundary ∧
    boundary.card = 682 ∧ (∏ q ∈ boundary, q) = upper * 19681 ∧
    (∏ q ∈ boundary, (q-1)) = 19680 * lower := by
  obtain ⟨ha,hedges,hc,hp,hd⟩ := winners
  exact insert_prime centres.toFinset ha hedges hc hp hd

/-- Among admissible sets whose Euler product exceeds two, the smallest
    possible maximum of the two size tests is attained at 682 primes.
    This concerns the local sieve conditions, without assuming the primes
    come from a single integer of the form 2q^e - 3. -/
theorem least_excess :
    ∃ W : Finset ℕ, W.card = 682 ∧
      (∀ r ∈ W, Nat.Prime r ∧ 5 ≤ r ∧ ∃ x : ℕ, (2*x^2) % r = 3 % r) ∧
      (∀ q ∈ W, ∀ r ∈ W, q ∣ r-1 → 2*(3 : ZMod q)^(2-1 : ℕ) = 1) ∧
      2 * (∏ q ∈ W, (q-1)) < (∏ q ∈ W, q) ∧
      2 * (2^W.card-1)^2 < (∏ q ∈ W, q) ∧
      2 * (246*10^2566) < (∏ q ∈ W, q) ∧
      ∀ e : ℕ, Even e → 2 ≤ e →
      ∀ S : Finset ℕ, (∀ r ∈ S, r.Prime ∧ 5 ≤ r ∧ ∃ x : ℕ, (2*x^e) % r = 3 % r) →
      (∀ q ∈ S, ∀ r ∈ S, q ∣ r-1 → 2*(3 : ZMod q)^(e-1) = 1) →
      2 * (∏ q ∈ S, (q-1)) < (∏ q ∈ S, q) →
      (∏ q ∈ W, q) ≤ max (∏ q ∈ S, q) (2 * (2^S.card-1)^e) := by
  obtain ⟨ha,hg,hc,hp,hd⟩ := boundary_facts
  obtain ⟨_,_,_,hr,hs,hlarge⟩ := boundary_checks
  refine ⟨boundary,hc,ha,hg,?_,?_,?_,?_⟩
  · rw [hd,hp]
    exact hr
  · rw [hc,hp]
    exact hs
  · rw [hp]
    exact hlarge
  intro e he h2 S hm hedge hbad
  rw [hp]
  by_contra h
  obtain ⟨hp',hs'⟩ := max_lt_iff.mp (lt_of_not_ge h)
  have hh := estimate OMA.R_oeis_a067843_R1_H2_R1_H3_R3.isSquare_three_iff
    he h2 hm hedge hp' hs'
  have hl : 0 < lower := by decide +kernel
  have hu : upper ≤ 2 * lower := by decide +kernel
  exact (not_le.mpr hbad) (Nat.le_of_mul_le_mul_right
    ((hh.trans (Nat.mul_le_mul_right _ hu)).trans (le_of_eq (by rw [mul_right_comm]))) hl)

end A067843Comparison

open A067843Comparison

theorem OMA.solution : OMA.R_oeis_a067843_R1_H2_R1_H3_R3_H1_R1.H1 := by
  intro e he h2 _ S hs hedge hprod hsize
  have hC : 2*(246*10^2566) < upper * 19681 := by decide +kernel
  have h := estimate OMA.R_oeis_a067843_R1_H2_R1_H3_R3.isSquare_three_iff
    he h2 hs hedge (hprod.trans hC) ((Nat.mul_lt_mul_of_pos_left hsize (by decide : 0 < 2)).trans hC)
  have hl : 0 < lower := by decide +kernel
  have hu : upper ≤ 2 * lower := by decide +kernel
  apply Nat.le_of_mul_le_mul_right _ hl
  exact (h.trans (Nat.mul_le_mul_right _ hu)).trans
    (le_of_eq (by rw [mul_right_comm]))
