import OMAReductions.R_oeis_a282585_R2

-- Credit: @retiredrats
-- A certified chain with overlapping translates of [4976,10099999].
namespace Chain282
open OMA.S_oeis_a282585

def ds : ℕ → ℕ → List ℕ :=
  Nat.rec (fun _ => []) (fun _ f n => if n = 0 then [] else n%10 :: f (n/10))

theorem digits (k n : ℕ) (h : n < 10^k) : ds k n = Nat.digits 10 n := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at h
    rw [show n=0 by omega,Nat.digits_zero]
    rfl
  | succ k ih =>
    change (if n=0 then [] else n%10 :: ds k (n/10)) = _
    by_cases e : n=0
    · simp [e]
    rw [if_neg e, Nat.digits_eq_cons_digits_div (by decide : 1<10) e,
      ih _ (by rw [pow_succ] at h; omega)]

def block : ℕ → ℕ → ℕ :=
  Nat.rec (fun a => a + 1) (fun k recu a => recu a * recu (a + 2^k))

theorem dvdBlock (k a d : ℕ) (hl : a < d) (hu : d ≤ a + 2^k) : d ∣ block k a := by
  induction k generalizing a with
  | zero =>
    rw [pow_zero] at hu
    have : d = a+1 := by omega
    rw [this]
    exact dvd_refl _
  | succ k ih =>
    change d ∣ block k a * block k (a + 2^k)
    rw [pow_succ] at hu
    by_cases h : d ≤ a + 2^k
    · exact dvd_mul_of_dvd_left (ih a hl h) _
    · exact dvd_mul_of_dvd_right (ih _ (by omega) (by omega)) _

def depth (n : ℕ) :=
  if n ≤ 3 then 1 else if n < 16 then 2 else if n < 256 then 4 else
  if n < 65536 then 8 else if n < 16777216 then 12 else 16

def checkP (p : ℕ) : Bool :=
  decide (p = 2 ∨ (2 ≤ p ∧ p ≤ 2^(depth p) * 2^(depth p) ∧ Nat.gcd p (block (depth p) 0) = 1))

theorem checkedPrime (p : ℕ) (h : checkP p = true) : p.Prime := by
  unfold checkP at h
  rw [decide_eq_true_eq] at h
  rcases h with rfl|h
  · exact Nat.prime_two
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
  intro d hl hu hd
  have hv : d ≤ 2^(depth p) := by
    have hp := (Nat.le_sqrt.mp hu).trans h.2.1
    by_contra hn
    exact (not_lt.mpr hp) (Nat.mul_self_lt_mul_self (by omega))
  exact Nat.not_coprime_of_dvd_of_dvd hl hd (dvdBlock (depth p) 0 d (by omega) (by omega)) h.2.2

def valid (F : List ℕ) : Bool :=
  let n := F.prod
  F.all checkP && decide F.Nodup && decide (0<n ∧ n<10^10) &&
    decide ((ds 10 n).reverse = ds 10 n)

theorem decode {F : List ℕ} (h : valid F = true) : IsSquarefreePalindrome F.prod := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨p,nd⟩,lo,hi⟩,eq⟩ := h
  rw [digits _ _ hi] at eq
  have perm := Nat.primeFactorsList_unique (show F.prod = F.prod from rfl)
    (fun x hx => checkedPrime x (p x hx))
  exact ⟨lo,(Nat.squarefree_iff_nodup_primeFactorsList lo.ne').mpr (perm.nodup_iff.mp nd),eq⟩


def bad : Finset ℕ := {48,52,53,54,92,96,97,98,131,1098,1411,1492,4914,4964,4975}

def anchors : List (List ℕ) :=
  [[],[11,359,2549],[2,11,916141],[7,11,13,30203],[3,11,1212121],[5,11,910691],[2,11,2735323],[3,11,2129279],
    [3,11,2423909],[11,8188819],[7,389,36787],[89,1013,1223],[269,447409],[130444031],[1787,78643],[150626051],
    [160717061],[3,56932357],[3,11,463,11839],[3671,52021],[2,3,33510017],[2,7,103,137,1063],[2,2609,42179],[2,2087,55103],
    [2,3,19,1039,2027],[2,3,41666657],[2,31,4195001],[2,709,190409],[2,839,166919],[2,144999991],[3,100030001],[3767,82339],
    [31,73,137,1033],[103,313,10247],[340444043],[11,17,601,3119],[7,3541,14549],[370717073],[380808083],[390898093],
    [3,11287,11813],[2,17,12061471],[2,1783,117779],[2,11,19549547],[2,11,59,257,1319],[2,23,43,139,1637],[2,2243,102539],[2,3,2309,33931],
    [2,239999987],[2,13,18849619],[5,3163,31627],[5,11,61,152093],[3,5,131,264631],[5,106018007],[5,31,1297,2687],[5,59,1865329],
    [5,112072613],[5,113999993],[5,5953,19489],[5,7,17,991901],[2,17,17655059],[2,3,101666651],[2,157,677,2917],[2,8291,37993],
    [2,23,31,448871],[2,4217,77069],[2,3,179,614609],[2,3,61,199,9199],[2,13,97,269663],[2,13,107,197,1259],[700090007],[7,13,7804187],
    [6379,112913],[730363037],[740454047],[41,3659,5003],[760636067],[19,40564583],[71,397,27701],[3,11,43,107,5209],
    [19,42105263],[2,11,3719,9901],[2,11,47,229,3463],[2,3,89,157,9901],[2,3,127,401,2749],[2,9901,42929],[2,429999979],[2,7,6277,9901],
    [2,3,11,13,1025641],[2,29,919,16699],[11,227,360497],[19,643,74507],[1871,491899],[930434039],[43,21872443],[13,113,647111],
    [3,19,257,65581],[2029,478451],[980868089],[13,76227623],[7,11,13,101,9901],[11,853,107747],[11,421,220471],[11,29,3231979],
    [3,11,37,852581],[11,53,197,9151],[11,167,577573],[11,17,5727223],[11,61,1611031],[11,99181991],[3,11,33363667],[3,7,11,263,18287],
    [11,2711,37591],[3,11,37,557,1663],[11,23,4509887],[11,31,43,78497],[11,19,29,191551],[11,19,113,179,277],[11,73,103,109,131],[11,241,449261],
    [11,2383,45817],[11,263,418597],[3,11,37,101,9901],[11,113,491,2017],[11,112818311],[11,113726411],[11,29,43,107,859],[11,337,342803],
    [11,116423711],[11,139,463,1823],[11,73,137,11821],[11,17,7007113],[11,17,23,31,9901],[11,67,1804763],[7,11,53,101,3251],[11,101,1215121],
    [11,123636421],[11,124545521],[3,11,41818207],[3,11,37,1138411],[11,23,67,82591],[3,11,47,909091],[11,1487,86813],[7,11,18571433],
    [11,17,151,50993],[7,11,13,101,14341],[11,653,203227],[11,41,3258691],[11,134505431],[11,97,1395923],[11,136303631],[11,137202641],
    [11,29,293,16253],[7,11,19857263],[11,139908941],[11,47,71,42193],[11,101,367,3823],[11,41,3478201],[7,11,20500763],[11,144404441],
    [11,31,4687211],[11,101,409,3539],[11,147101651],[11,53,241,11587],[7,11,13,103,15887],[11,89,1683359],[11,29,5197519],[11,2083,72797],
    [3,11,5051,10067],[7,11,21922193],[3,11,51454817],[7,11,17,101,12919],[11,67,593,3931],[7,11,13,1193,1447],[11,59,1439,1861],[11,179,887759],
    [3,11,109,488743],[11,13,1811,6827],[7,11,19,761,1597],[3,11,223,229,1061],[11,163455361],[11,23,7146277],[7,11,13,359,5059],[11,166182571],
    [11,73,2288927],[3,11,61,137,6701],[11,13,12993067],[7,11,709,34217],[3,11,56909357],[11,171637171],[11,172546271],[11,127,1365703],
    [11,503,346627],[11,29,89,67901],[11,176151581],[11,59,3000859],[11,177939781],[11,19,101,93199],[7,11,2803,9161],[11,180647081],
    [11,683,265807],[2,11,41,2225051],[2,11,193,475037],[2,11,92136691],[2,3,11,30863747],[2,11,93045791],[2,11,101,925741],[2,3,11,31318297],
    [2,7,11,13487063],[2,11,94863991],[2,7,11,13,19,29,1901],[2,7,11,13,17,61703]]

def steps : List (List ℕ) → ℕ → Bool
  | [], a => decide (2110099901 ≤ a + 10099999)
  | f :: L, a => decide (f.prod ≤ a + 10095024) && steps L f.prod

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
theorem checked : anchors.all valid=true ∧ steps anchors 1=true := by decide +kernel

theorem walk (L : List (List ℕ)) (a n : ℕ) (ha : IsSquarefreePalindrome a)
    (ok : L.all valid = true) (hs : steps L a = true)
    (hl : a+4976 ≤ n) (hu : n ≤ 2110099901) :
    ∃ p : ℕ, IsSquarefreePalindrome p ∧ p+4976 ≤ n ∧ n ≤ p+10099999 := by
  induction L generalizing a with
  | nil =>
    rw [steps,decide_eq_true_eq] at hs
    exact ⟨a,ha,hl,by omega⟩
  | cons f L ih =>
    by_cases h : n ≤ a+10099999
    · exact ⟨a,ha,hl,h⟩
    rw [steps,Bool.and_eq_true,decide_eq_true_eq] at hs
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact ih _ (decode ok.1) ok.2 hs.2 (by omega)

theorem few (p : ℕ) (hp : p ∈ ({1,2,3,5} : Finset ℕ)) : IsSquarefreePalindrome p := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl
  · exact decode (F:=[]) (by decide +kernel)
  · exact decode (F:=[2]) (by decide +kernel)
  · exact decode (F:=[3]) (by decide +kernel)
  · exact decode (F:=[5]) (by decide +kernel)

theorem adjust : ∀ k ∈ bad, ∃ p ∈ ({1,2,3,5} : Finset ℕ),
    p+3 ≤ k+1 ∧ k+1-p ∉ bad := by decide +kernel

theorem large {n : ℕ} (h : 4976 ≤ n) : n ∉ bad := by
  simp only [bad,Finset.mem_insert,Finset.mem_singleton]
  omega

end Chain282
open Chain282

theorem OMA.solution : OMA.R_oeis_a282585_R2.H3 := by
  intro n l u
  by_cases h : n ≤ 4976
  · by_cases b : n-1 ∈ bad
    · obtain ⟨p,hp,e,nb⟩ := adjust _ b
      rw [show n-1+1=n by omega] at e nb
      exact ⟨p,n-p,few _ hp,by omega,by omega,nb,by omega⟩
    · exact ⟨1,n-1,few _ (by decide),by omega,by omega,b,by omega⟩
  obtain ⟨p,hp,lo,hi⟩ := walk anchors 1 n (few _ (by decide)) checked.1 checked.2 (by omega) u
  exact ⟨p,n-p,hp,by omega,by omega,large (by omega),by omega⟩
