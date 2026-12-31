import OMAReductions.R_oeis_a364197_R1
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A364197
/-!
A repeated-delay criterion for the square-lag recurrence.
Table facts are from the parent reduction by @Qwert-ly.
Consider the first high term after the initial segment for which
the square reaches its own index. For the upper half of the record
heights up to that term, charge each first arrival its squared delay.
Distinct small delays would cost more than the available indices.
-/
namespace OMA.R_oeis_a364197_R1_H1_R2
open OMA.S_oeis_a364197
open OMA.R_oeis_a364197_R1 (past safe_lookup zero_value)
open Finset

lemma decode (b : ℕ → ℕ)
    (z : b 0 = 0)
    (test : ∀ i ∈ range 1025, (b i)^2 ≤ 2*i ∧ (44 ≤ i → (b i)^2 < i) ∧ b i ≤ 19 ∧
       (i < 1024 → b (i+1) = b (Nat.dist i ((b i)^2)) + 1)) :
    ∀ j ≤ 1024, (a j)^2 ≤ 2*j ∧ (44 ≤ j → (a j)^2 < j) ∧ a j ≤ 19 := by
  have eq : ∀ j ≤ 1024, a j = b j := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      cases j with
      | zero => exact zero_value.trans z.symm
      | succ i =>
        obtain ⟨u,_,_,e⟩ := test i (mem_range.mpr (by omega))
        have l := ih i (by omega) (by omega)
        rw [safe_lookup (by rwa [l]), l, e hj, ih _ _ _]
        all_goals
          unfold Nat.dist
          omega
  intro j hj
  obtain ⟨u,v,w,_⟩ := test j (mem_range.mpr (by omega))
  rw [eq j hj]
  exact ⟨u,v,w⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
lemma small {j : ℕ} (hj : j ≤ 1024) :
    (a j)^2 ≤ 2*j ∧ (44 ≤ j → (a j)^2 < j) ∧ a j ≤ 19 := by
  refine decode (fun i => (3264973157847159144825858146605539227131731087243958112110782442452339015779130190038899218032184177531226640031013520793430342859678043904041676677847081839754845665240280123335650191198317085028267826346399209352251936290729619106346280220859673934894618755449815057687651157899317376220996973203728339741301488142333167810303213234527615682440060910883435165502927263447903609383948890858388193464070847862245162702752603155175263321786893885394809715693449073355777851423656722001752651005958068134342668466392466151219183452488823109798947786746379551091053980093078109060383081013712384337433342785480954955607095085451439901503096919700251093072877519001676571590746157834101545780160507619094749307370244951748672759915756193879864236081008464587068332467759855448112041437166668228444881204338604804951592878837665702254294437394039404128552173617382380199586844664639994743615206803216437630568596007444397839798919852489523579225905783636453830762279985010072022531784979589880939415861347867993977845738244882873383439085327295465476914797439340215577478833915309406283336642014003056455923979862017570086735093995795735790283645875275156296767267179078179038330108562473231261894485034673713039529178367921728866852401505110745239679522820390227056812089455103871202858255196184495162808286420058811706597776888013736021192305898063892920081767485011722192131212606042168432389588240029952799311223823163571856098048987713118519400870189068093360619698733552075317394694358656145911765355087709757521935767598680789870629733073952 >>> (5*i)) % 32) (by decide +kernel) ?_ j hj
  decide +kernel

lemma sqsum (t : ℕ) : 6 * (∑ j ∈ range t, j^2) + 3*t^2 = 2*t^3 + t := by
  induction t with
  | zero => simp
  | succ t ih => rw [sum_range_succ]; linarith

/-- Every delay below T can save T²−x² on its nominal charge.
If none repeats, the savings cannot exceed those of 1,...,T-1. -/
lemma repeat_charge (k d T : ℕ) (hk : 33 ≤ k) (hd : d = k / 2)
    (ht : T = k / 4 + 1) (x : ℕ → ℕ) (hp : ∀ i < d, 1 ≤ x i)
    (budget : (k-d)^2 + (∑ i ∈ range d, ((x i)^2+1)) ≤ k^2) :
    ∃ i < d, ∃ j < d, i < j ∧ x i = x j ∧ x i < T := by
  by_contra! distinct
  let S := (range d).filter fun i => x i < T
  let g := fun z : ℕ => T^2-z^2
  have inj : Set.InjOn x (↑S : Set ℕ) := by
    intro i hi j hj e
    obtain ⟨hi,li⟩ := mem_filter.mp hi
    obtain ⟨hj,lj⟩ := mem_filter.mp hj
    rw [mem_range] at hi hj
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (li.not_ge (distinct i hi j hj h e))
    · exact h
    · exact False.elim (lj.not_ge (distinct j hj i hi h e.symm))
  have sub : S.image x ⊆ (range T).erase 0 := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨h,l⟩ := mem_filter.mp hi
    exact mem_erase.mpr ⟨Nat.ne_of_gt (hp i (mem_range.mp h)),mem_range.mpr l⟩
  have save : (∑ i ∈ range d, g (x i)) + T^2 ≤ ∑ j ∈ range T, g j := by
    have eq : ∑ i ∈ range d, g (x i) = ∑ i ∈ S, g (x i) := by
      symm
      apply sum_subset (filter_subset _ _)
      intro i hi hn
      have : T ≤ x i := le_of_not_gt fun l => hn (mem_filter.mpr ⟨hi,l⟩)
      exact Nat.sub_eq_zero_of_le (Nat.pow_le_pow_left this 2)
    rw [eq, ← sum_image (f:=g) inj]
    have h := sum_le_sum_of_subset sub (f:=g)
    have v := sum_erase_add (range T) g (mem_range.mpr (show 0 < T by omega))
    rw [show g 0 = T^2 by simp [g]] at v
    omega
  have eq : (∑ j ∈ range T, g j) + (∑ j ∈ range T, j^2) = T^3 := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _j ∈ range T, T^2 := by
        apply sum_congr rfl
        intro j hj
        exact Nat.sub_add_cancel (Nat.pow_le_pow_left (mem_range.mp hj).le 2)
      _ = _ := by simp; ring
  have bill : d * (T^2+1) ≤ (∑ i ∈ range d, ((x i)^2+1)) + ∑ i ∈ range d, g (x i) := by
    rw [← sum_add_distrib, ← card_range d, ← smul_eq_mul, ← sum_const, card_range]
    exact sum_le_sum (fun i _ => by dsimp [g];omega)
  have hh : 9 ≤ T := by omega
  have pp : 12*(T-1)*(T^2-6*T+2) ≤ 6*d*(T^2-2*k+d+1) := by
    have lt : 6*T ≤ T^2 := by nlinarith
    have kk : 2*k ≤ T^2 := by nlinarith [show k ≤ 4*T by omega]
    apply Nat.mul_le_mul <;> omega
  have e := sqsum T
  have lt : 6*T ≤ T^2 := by nlinarith
  have kk : 2*k ≤ T^2 := by nlinarith [show k ≤ 4*T by omega]
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hh
  have gt : 4*T^3 < 12*(T-1)*(T^2-6*T+2) + 3*T^2 + T := by
    zify [lt,show 1 ≤ T by omega]
    rw [hu]
    push_cast
    nlinarith [show 0 ≤ (u:ℤ)^3 by positivity]
  have kd : d ≤ k := by omega
  zify [kk,lt,kd,show 1 ≤ T by omega] at pp budget gt bill save eq e
  linarith

lemma arrive (n k : ℕ) (hv : a n = k)
    (pre : ∀ t < n, 44 ≤ t → (a t)^2 < t)
    (h : ℕ) (lo : 17 ≤ h) (hi : h ≤ k) :
    ∃ p : ℕ, p < n ∧ 44 ≤ p ∧ a (p+1) = h ∧ (∀ j ≤ p, a j < h) ∧
      1 ≤ a p ∧ ∃ q, p = q + (a p)^2 ∧ a q + 1 = h := by
  have he : ∃ t : ℕ, h ≤ a t := ⟨n, by omega⟩
  have b : h ≤ a (Nat.find he) := Nat.find_spec he
  have bn : Nat.find he ≤ n := Nat.find_min' he (by omega : h ≤ a n)
  have b0 : 44 < Nat.find he := by
    by_contra! z
    have sq := (small (j:=Nat.find he) (by omega)).1
    have := Nat.pow_le_pow_left (lo.trans b) 2
    omega
  obtain ⟨p,e⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find he ≠ 0 by omega)
  rw [e] at b bn b0
  have first : ∀ j ≤ p, a j < h := by
    intro j hj
    exact lt_of_not_ge (Nat.find_min he (by omega : j < Nat.find he))
  have low : 1 ≤ a p := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
    rw [OMA.R_oeis_a364197_R1.lookup]
    omega
  have u := pre p (by omega) (by omega)
  have v := safe_lookup (i:=p) (by omega)
  rw [Nat.dist_eq_sub_of_le_right u.le] at v
  have w := first (p-(a p)^2) (Nat.sub_le _ _)
  change h ≤ a (p+1) at b
  have fresh : a (p+1) = h := le_antisymm (v.trans_le (Nat.succ_le_of_lt w)) b
  exact ⟨p,by omega,by omega,fresh,first,low,p-(a p)^2,(Nat.sub_add_cancel u.le).symm,by omega⟩

lemma telescope (d : ℕ) (r : ℕ → ℕ)
    (h : ∀ i < d, r i + ((a (r (i+1)))^2+1) ≤ r (i+1)) :
    r 0 + (∑ i ∈ range d, ((a (r (i+1)))^2+1)) ≤ r d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ, ← add_assoc]
    exact (Nat.add_le_add_right (ih (by intro i hi; exact h i (by omega))) _).trans
      (h d (by omega))

/-- At two record rises out of the same low height, both more than
doubling it, the lookups cannot form a three-term arithmetic progression. -/
def H1 : Prop :=
  ∀ i x : ℕ, 44 ≤ i → 0 < x → a i = x → 18 ≤ a (i+1) → 2*x < a (i+1) →
    (∀ t ≤ i, a t < a (i+1)) →
    a (i+x^2+1) = x → (∀ t ≤ i+x^2+1, a t < a (i+x^2+1+1)) →
    i+x^2+1+1 ≤ 4*(a (i+1)-1)^2 → False

/-- A second such record using an intervening occurrence for its
lookup has to lie outside this quadratic window. -/
def H2 : Prop :=
  ∀ i j x : ℕ, 44 ≤ i → 0 < x → a i = x → 18 ≤ a (i+1) → 2*x < a (i+1) →
    (∀ t ≤ i, a t < a (i+1)) →
    i+x^2+1 < j → a j = x → (∀ t ≤ j, a t < a (j+1)) →
    4*(a (i+1)-1)^2 < j+1

lemma meeting (near : H1) (far : H2) (n k : ℕ) (hl : 1024 < n) (hv : a n = k)
    (pre : ∀ t < n, 44 ≤ t → (a t)^2 < t) (bad : n ≤ k^2) : False := by
  have hk : 33 ≤ k := by
    by_contra! h
    have := Nat.pow_le_pow_left (show k ≤ 32 by omega) 2
    omega
  let d := k / 2
  let L := k - d
  have e : ∀ i : ℕ, i ≤ d →
      ∃ p : ℕ, p < n ∧ 44 ≤ p ∧ a (p+1) = L+i ∧ (∀ j ≤ p, a j < L+i) ∧
        1 ≤ a p ∧ ∃ q, p = q + (a p)^2 ∧ a q + 1 = L+i :=
    fun i hi => arrive n k hv pre _ (by dsimp [L,d] at *;omega) (by dsimp [L,d] at *;omega)
  choose! r hr using e
  have gap (i j : ℕ) (hij : i < j) (hj : j ≤ d) :
      r i + ((a (r j))^2+1) ≤ r j := by
    obtain ⟨q,hq,hv'⟩ := (hr j hj).2.2.2.2.2
    have lt : r i < q := by
      by_contra! l
      have := (hr i (by omega)).2.2.2.1 q l
      omega
    omega
  have h0 : 17 ≤ L := by dsimp [L,d];omega
  have d0 : 0 < d := by dsimp [d];omega
  have rl : L^2 < r 0 + 1 := by
    obtain ⟨_,p,v,_⟩ := hr 0 d0.le
    have ha : r 0 + 1 < n := by
      have := (hr 0 d0.le).1
      have : L < k := by dsimp [L,d];omega
      by_contra! hn
      rw [show r 0+1=n by omega] at v
      omega
    have := pre _ ha (by omega)
    simpa [v] using this
  have allot := telescope d r (fun i hi => gap i (i+1) (by omega) hi)
  have rd := (hr d le_rfl).1
  let x := fun i => a (r (i+1))
  have pos : ∀ i < d, 1 ≤ x i := fun i hi => (hr (i+1) hi).2.2.2.2.1
  have pay : (k-d)^2 + (∑ i ∈ range d, ((x i)^2+1)) ≤ k^2 := by
    change L^2 + (∑ i ∈ range d, ((a (r (i+1)))^2+1)) ≤ k^2
    omega
  obtain ⟨i,hi,j,hj,lt,eq,st⟩ := repeat_charge k d _ hk rfl rfl x pos pay
  have g := gap (i+1) (j+1) (by omega) hj
  obtain ⟨_,p,v,b,u,_⟩ := hr (i+1) hi
  obtain ⟨w,_,v',b',_⟩ := hr (j+1) hj
  rw [← v] at b
  rw [← v'] at b'
  dsimp [x] at eq st
  rw [← eq] at g
  have big : 2*a (r (i+1)) < a (r (i+1)+1) := by dsimp [L,d] at v;omega
  have win : r (j+1)+1 ≤ 4*(a (r (i+1)+1)-1)^2 := by
    have le : k ≤ 2*(a (r (i+1)+1)-1) := by dsimp [L,d] at v;omega
    have ht := Nat.pow_le_pow_left le 2
    rw [mul_pow] at ht
    omega
  rcases (show r (i+1)+(a (r (i+1)))^2+1 ≤ r (j+1) by omega).eq_or_lt with z|z
  · rw [← z] at eq b' win
    exact near _ _ p u rfl (by omega) big b eq.symm b' win
  · exact win.not_gt (far _ _ _ p u rfl (by omega) big b z eq.symm b')

theorem main : H1 → H2 → OMA.R_oeis_a364197_R1.H1 := by
  intro near far
  have strict : ∀ n, 44 ≤ n → (a n)^2 < n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases le : n ≤ 1024
      · exact (small le).2.1 hn
      exact lt_of_not_ge (meeting near far n (a n) (by omega) rfl ih)
  intro n
  by_cases h : n < 44
  · exact (small (by omega)).1
  have := strict n (by omega)
  omega

end OMA.R_oeis_a364197_R1_H1_R2
