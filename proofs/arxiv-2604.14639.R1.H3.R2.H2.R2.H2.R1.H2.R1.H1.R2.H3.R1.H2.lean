import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R2_H3_R1


/-!
# Fixed exponents from three to seven

For B = a^l and each power l we use a truncated polynomial P in r,B.
The coefficient identities give D P = Q Φ mod B^m, with Φ the difference
of rows divided by B. Each identity is checked at more points than its
degree in r, with factorials clearing the denominators. After cancelling
a coprime factor in the cubic case, the row bound makes the resulting
multiple of P smaller in absolute value than B^m. This contradicts
the parity test at odd B. For l = 6 the size estimate uses a ≥ 1350.

The five certificates and original verifiers are due to xg15. For powers
six and seven, reconstruct quotient coefficients at one large base,
verify coefficient bounds and use forward differences for integrality.
The formal
series and contact method originate with o4 and xg7.
-/

namespace Cubic
open Finset Polynomial

def D : ℤ := 113799168000
def val (x : ℤ) (u : List ℤ) := u.foldr (fun a s => a+x*s) 0
def co (p : List (List ℤ)) (i : ℕ) := (p[i]?).getD []
def fg (r i : ℕ) := ((r+1).choose (i+1):ℤ)^3 - (r.choose (i+1):ℤ)^3
def diff (r i : ℕ) :=
  let b (x : ℕ) := x.descFactorial (i+1)/(i+1).factorial
  (b (r+1):ℤ)^3 - (b r:ℤ)^3

def check (p q : List (List ℤ)) (x k : ℕ) :=
  D * val x (co p k) ==
    ((List.range (k+1)).map (fun i => val x (co q i)*diff x (k-i))).sum

lemma sum_list {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append,List.sum_append,ih,sum_range_succ]; simp

lemma diff_eq (x i : ℕ) : diff x i = fg x i := by
  have e (x k : ℕ) : x.descFactorial k/k.factorial = x.choose k := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]
  simp only [diff,fg,e]

noncomputable def rep (u : List ℤ) : ℤ[X] :=
  u.foldr (fun a s => C a+X*s) 0

lemma eval_rep (x : ℤ) (u : List ℤ) : (rep u).eval (x:ℤ) = val x u := by
  induction u with
  | nil => simp [rep,val]
  | cons a u ih =>
    change eval x (C a+X*rep u) = a+x*val x u
    simp [ih]

lemma deg_rep (u : List ℤ) : (rep u).natDegree ≤ u.length-1 := by
  induction u with
  | nil => simp [rep]
  | cons a u ih =>
    cases u with
    | nil => simp [rep]
    | cons b u =>
      change (C a+X*rep (b::u)).natDegree ≤ (a::b::u).length-1
      apply (natDegree_add_le _ _).trans
      simp only [natDegree_C,List.length_cons]
      apply max_le (by omega)
      apply natDegree_mul_le.trans
      rw [natDegree_X]
      simp only [List.length_cons] at ih
      omega

noncomputable def fall (u : ℤ[X]) : ℕ → ℤ[X]
  | 0 => 1
  | k+1 => (u-C (k:ℤ))*fall u k

lemma eval_fall (x n k : ℕ) (u : ℤ[X]) (hu : u.eval (x:ℤ) = n) :
    (fall u k).eval (x:ℤ) = (n.descFactorial k:ℤ) := by
  induction k with
  | zero => simp [fall]
  | succ k ih =>
    rw [fall,eval_mul,eval_sub,hu,eval_C,ih,Nat.descFactorial_succ,Nat.cast_mul]
    by_cases t : k ≤ n
    · rw [Nat.cast_sub t]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
      simp

lemma deg_fall (u : ℤ[X]) (hu : u.natDegree ≤ 1) (k : ℕ) : (fall u k).natDegree ≤ k := by
  induction k with
  | zero => simp [fall]
  | succ k ih =>
    rw [fall]
    apply natDegree_mul_le.trans
    have p := natDegree_sub_le u (C (k:ℤ))
    rw [natDegree_C] at p
    omega

noncomputable def facP (i : ℕ) (u : ℤ[X]) :=
  C (((10).factorial/(i+1).factorial:ℕ) : ℤ)*fall u (i+1)
noncomputable def dg (i : ℕ) : ℤ[X] := (facP i (X+1))^3 - (facP i X)^3

lemma eval_facP (x n i : ℕ) (u : ℤ[X]) (hu : u.eval (x:ℤ) = n) (hi : i < 10) :
    (facP i u).eval (x:ℤ) = ((10).factorial:ℤ)*n.choose (i+1) := by
  rw [facP,eval_mul,eval_C,eval_fall x n _ u hu,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, ← mul_assoc, ← Nat.cast_mul,Nat.div_mul_cancel (Nat.factorial_dvd_factorial hi)]

lemma eval_dg (x i : ℕ) (hi : i < 10) :
    (dg i).eval (x:ℤ) = ((10).factorial:ℤ)^3*fg x i := by
  have xp : (X+1:ℤ[X]).eval (x:ℤ) = ((x+1:ℕ):ℤ) := by simp
  rw [dg,eval_sub,eval_pow,eval_pow,eval_facP _ _ _ _ xp hi,
    eval_facP x x i X eval_X hi,fg,mul_pow,mul_pow,mul_sub]

lemma deg_dg (i : ℕ) : (dg i).natDegree ≤ 3*(i+1) := by
  have est (u : ℤ[X]) (hu : u.natDegree ≤ 1) : ((facP i u)^3).natDegree ≤ 3*(i+1) := by
    apply natDegree_pow_le.trans
    exact Nat.mul_le_mul_left _ ((natDegree_C_mul_le _ _).trans (deg_fall u hu (i+1)))
  exact (natDegree_sub_le _ _).trans (max_le (est (X+1) (by apply (natDegree_add_le _ _).trans; simp)) (est X (by simp)))

lemma interp (p q : List (List ℤ)) (k : ℕ) (hk : k < 10)
    (hp : (co p k).length ≤ 34)
    (hq : ∀ i ≤ k, (co q i).length ≤ 3*(i+1))
    (h : ∀ x < 34, check p q x k = true) (r : ℕ) :
    D*val r (co p k) = ∑ i ∈ range (k+1), val r (co q i)*fg r (k-i) := by
  let m := ((10).factorial:ℤ)^3
  let f := C (m*D)*rep (co p k)
  let g := ∑ i ∈ range (k+1), rep (co q i)*dg (k-i)
  have fdeg : f.natDegree ≤ 33 :=
    (natDegree_C_mul_le _ _).trans ((deg_rep _).trans (by omega))
  have gdeg : g.natDegree ≤ 33 := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    have ii : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
    exact natDegree_mul_le.trans (le_trans (Nat.add_le_add (deg_rep _) (deg_dg _))
      (by have := hq i ii; omega))
  have ef (x : ℕ) : f.eval (x:ℤ) = m*(D*val x (co p k)) := by simp [f,eval_rep,mul_assoc]
  have eg (x : ℕ) : g.eval (x:ℤ) = m*∑ i ∈ range (k+1), val x (co q i)*fg x (k-i) := by
    rw [mul_sum]
    dsimp [g]
    rw [eval_finsetSum]
    refine sum_congr rfl fun i _ => ?_
    rw [eval_mul,eval_rep,eval_dg _ _ (by omega)]
    dsimp [m]
    ring
  have e : f=g := by
    apply eq_of_degrees_lt_of_eval_index_eq (v:=fun i : ℕ => (i:ℤ)) (range 34)
      (by intro i _ j _ he; exact Int.ofNat_inj.mp he)
    · apply degree_le_natDegree.trans_lt
      rw [card_range]; exact_mod_cast (Nat.lt_succ_of_le fdeg)
    · apply degree_le_natDegree.trans_lt
      rw [card_range]; exact_mod_cast (Nat.lt_succ_of_le gdeg)
    · intro x hx
      rw [ef,eg]
      have ok := h x (mem_range.mp hx)
      congr 1
      simpa only [check, beq_iff_eq, sum_list, diff_eq] using ok
  apply mul_left_cancel₀ (by dsimp [m]; positivity : m ≠ 0)
  rw [← ef,← eg,e]

def conv (u f : ℕ → ℤ) (k : ℕ) := ∑ i ∈ range (k+1), u i*f (k-i)

lemma convolution (n : ℕ) (q : ℤ) (u f : ℕ → ℤ)
    (h : q^n ∣ ∑ i ∈ range n, q^i*f i) :
    q^n ∣ ∑ i ∈ range n, q^i*conv u f i := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    have h' : q^n ∣ ∑ i ∈ range n, q^i*f i := by
      have t := (pow_dvd_pow q (by omega : n ≤ n+1)).trans h
      rw [sum_range_succ] at t
      exact (dvd_add_left (dvd_mul_right _ _)).mp t
    let v := fun i => u (i+1)
    have split (i : ℕ) : conv u f (i+1) = conv v f i+u 0*f (i+1) := by
      simp only [conv,sum_range_succ' _ (i+1),Nat.add_sub_add_right,v,Nat.sub_zero]
    have eq : (∑ i ∈ range (n+1), q^i*conv u f i) =
        q*(∑ i ∈ range n, q^i*conv v f i) + u 0*(∑ i ∈ range (n+1), q^i*f i) := by
      rw [sum_range_succ' _ n, sum_range_succ' (fun i => q^i*f i) n, mul_add,
        mul_sum, mul_sum, ← add_assoc, ← sum_add_distrib]
      congr 1
      · refine sum_congr rfl fun i _ => ?_
        rw [split,pow_succ]; ring
      · simp [conv]
    rw [eq]
    refine dvd_add ?_ (dvd_mul_of_dvd_right h _)
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih v h')

def value (p : List (List ℤ)) (x b : ℤ) :=
  ((List.range 10).map fun i => b^i*val x (co p i)).sum

lemma value_eq (p : List (List ℤ)) (x b : ℤ) :
    value p x b = ∑ i ∈ range 10, b^i*val x (co p i) := sum_list _ _
def pp : List (List ℤ) := [
  [-4198428330546124800, -22182537014835840000, -52237469989262361600, -61403042853687168000, -32641286784094771200],
  [-4500132462173747520, -15173224057177038720, -18985076301331627200, -6093782494287845760, -14001698880],
  [-2592886232148503040, -7239252849251611680, -6708996548705023200, -416266134779803680],
  [-515555308361589480, -1226015692865716320, -887469208906770540, 779184360],
  [-15835706384544616, -28415743940325342, -1885819572598014],
  [1281624690168311, 2043946274018547, 435406],
  [-31602039865378, -80649322649720],
  [-8270693290258, -92675],
  [214636330150],
  [-136]]

def qq : List (List ℤ) := [
  [-477777650923777987864166400000, -1091021303646188284988620800000, -1238183759493126865236787200000],
  [-512111330085163939218063360000, -190366283328839617385594880000, -53053047266045797635194880000, 156235026692679142028083200000, -36790613961734645062041600000, 309545939873281716309196800000],
  [-295068295937154498397470720000, 61383936625000663349329920000, -62425147421041612436275200000, 63873322983072227250339840000, 77417431648156546007040000000, -35631425403919400963604480000, 5859164962233299946700800000, 15752228822372895326208000000, -60189488308693667060121600000],
  [-58669765149532325981552640000, 36489729645534925004636160000, -34453151087216474088161280000, 54061133802942449591009280000, -20545140909691208177418240000, 38915933499757547012505600000, -24434241601592857213992960000, -24110543078140673390100480000, 30303895315702490746306560000, -17724526479458325002649600000, -961762839051495695155200000, 11106393676008950469427200000],
  [-1802090211253465359679488000, 2172582615250330510123008000, -1326081910350365042982912000, 4249583684222319042969600000, 7646945921777163952226304000, -15243921154227987675611136000, 9610689069951723988899840000, 6397083474450040818432000000, -28146635459686251174481920000, 22379911172029067994021888000, 12988341631238549280768000, -9779402450975705704912896000, 6908403591863598853324800000, -371772358263618162794496000, -2026618286901848273829888000],
  [145847823429411571765248000, -204944084868224050126848000, 177288784365986275627008000, 938838626847650538403430400, -5099989998723424452226252800, 11832764549909442019963084800, -12511689477051037970743603200, -2377024768373313390635520000, 19983844668678712048513843200, -21698644974737188208557363200, 6111203965879865690699366400, 9962417139429584074929868800, -10688250249262321506441216000, 2529556579440852562976256000, 2248700063016255728231116800, -1938681599957142274263859200, 176506705243209137113497600, 368939270929214885127782400],
  [-3596285843782848405504000, 1611031714046853783552000, 5955762389207983865856000, -590545513923380231418961920, 3509655232594802880548413440, -8940831100927987635645788160, 10679614654971996121228646400, -1205956417032574969355274240, -14833111791974619094200990720, 21008551468410416907049697280, -9395933366785254487235251200, -7287104949029945310136642560, 12783012063098551790743019520, -6043623223689252933264046080, -1946598603718469914533196800, 3575777831865581279766635520, -1243064153106412874905328640, -422783175000288491080151040, 472794856529394874135449600, -52329308249893851938764800, -67131745986224223314841600],
  [-941198015214542905344000, 2823594035097290821632000, -5647188059648243748864000, 380872825994732501469020160, -2472242122153213603939215360, 6844353745444102943183692800, -9290764537023393589211665920, 2964679771529681733151249920, 10878280163222736677966219520, -19287382604339490358960876800, 11987571717836099124049301760, 4335008205229802617214522880, -13492169731703469479193763200, 9120266873420348254897209600, 341116924207629732283578240, -4753542222990157439131176960, 2955634571458625343801569280, 62644724152294901937984000, -977947773657410528898670080, 422207295575456408463532800, 65834535035001900756677760, -106845269278330568722521600, 13215919527277334727984000, 12213999932631203347027200],
  [24425435793643315200000, -73276307380929945600000, 146552614761859891200000, -261121741906326330167531520, 1817553412942480165310853120, -5379007795396806337548948480, 8063778903352194448732392960, -3912535363501294962307908480, -7852698845002464261962451840, 17372793538851476981593372800, -13553382582375676551423136800, -1386842620955501453306320320, 13089566716760700208160454360, -11692748788945148373709042440, 1879346376643011058859253480, 5165462642668097758963036920, -4795648546698224595743566320, 945542684553126428561680800, 1323674735756537592517715280, -1074861183119748198171978960, 127539460038858700640092920, 234498747295700460919147320, -121109698872440857911987000, -7515105553749984443297640, 23028754090006697039465760, -3077479536964634591874000, -2222179108932243276493920],
  [-15476686848000, 46430060544000, -92860121088000, 190328723436367656535171584, -1383827127035006963212610304, 4322917168871207141482275456, -7021246208150781038236001152, 4381788553070790021822122752, 5544177445135629418335335600, -15443801411684631115970623904, 14386782131581574126604305924, -1279974089868950153179344776, -11986935693475880775800654291, 13559210174288443593767794895, -4386996030653313463854921443, -4810499217263852181153282514, 6475024041471521693194087057, -2444701451998635428053436419, -1284693869365835165449475835, 1853105338310278343566878888, -620974626603380749983621285, -287113714708199283725053023, 328840623650522866361612463, -68333165037501171688985994, -50948739851643822492960813, 31454562464251862941496907, 119902721925849067856043, -4805959321745659700771940, 682381598229605111976036, 404295029805019503854088]]




/-- A certificate for a half-open interval of interpolation points.
The interval is split into small blocks to bound kernel memory. -/
structure Checked (lo hi : ℕ) : Type where
  spec : ∀ x, lo ≤ x → x < hi → ((List.range 10).all fun k => check pp qq x k) = true

def certify (lo hi : ℕ)
    (h : ((List.range (hi-lo)).all fun j =>
      (List.range 10).all fun k => check pp qq (j+lo) k) = true) :
    Checked lo hi := by
  constructor
  intro x hl hu
  have e := List.all_eq_true.mp h (x-lo) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hl] at e
  exact e

def joinChecks {u v w : ℕ} (a : Checked u v) (b : Checked v w) : Checked u w := by
  constructor
  intro x lo hi
  rcases lt_or_ge x v with e|e
  · exact a.spec x lo e
  · exact b.spec x e hi

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part0 : Checked 0 5 := certify 0 5 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part5 : Checked 5 10 := certify 5 10 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part10 : Checked 10 15 := certify 10 15 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part15 : Checked 15 20 := certify 15 20 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part20 : Checked 20 25 := certify 20 25 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part25 : Checked 25 30 := certify 25 30 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part30 : Checked 30 34 := certify 30 34 (by decide +kernel)

theorem allChecks : ((List.range 34).all fun x => (List.range 10).all fun k => check pp qq x k) = true := by
  have total : Checked 0 34 := (joinChecks (joinChecks part0 (joinChecks part5 part10)) (joinChecks (joinChecks part15 part20) (joinChecks part25 part30)))
  exact List.all_eq_true.mpr fun x hx => total.spec x (Nat.zero_le _) (List.mem_range.mp hx)

lemma integral (x : ℕ) (b : ℤ)
    (hd : b^10 ∣ ∑ i ∈ range 10, b^i*fg x i) :
    b^10 ∣ D*value pp x b := by
  have sizes : ((List.range 10).all fun i =>
      decide ((co pp i).length ≤ 34) && decide ((co qq i).length ≤ 3*(i+1))) = true := by
    decide +kernel
  simp only [List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq] at sizes
  have chk := allChecks
  simp only [List.all_eq_true,List.mem_range] at chk
  let u (i : ℕ) := val x (co qq i)
  have e (k : ℕ) (hk : k < 10) : D*val x (co pp k) = conv u (fg x) k :=
    interp pp qq k hk (sizes k hk).1 (fun i hi => (sizes i (by omega)).2)
      (fun z hz => chk z hz k hk) x
  rw [value_eq, mul_sum]
  convert convolution 10 b u (fg x) hd using 1
  apply sum_congr rfl
  intro i hi
  rw [← e i (mem_range.mp hi)]
  ring

def cost (v : List ℤ) : ℕ := v.foldr (fun z s => z.natAbs+11000*1000^4*s) 0
def total (p : List (List ℤ)) : ℕ :=
  ((List.range 10).map (fun i => 1000^(3*i)*cost (co p i))).sum

lemma scaled (a x : ℕ) (ha : 1000 ≤ a) (hx : x ≤ 11000*a^4)
    (v : List ℤ) (n : ℕ) (hv : 4*(v.length-1) ≤ n) :
    1000^n*(val x v).natAbs ≤ a^n*cost v := by
  induction v generalizing n with
  | nil => simp [val,cost]
  | cons z u ih =>
    have t : 1000^n*z.natAbs ≤ a^n*z.natAbs := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ha _)
    cases u with
    | nil => simpa [val,cost] using t
    | cons w u =>
      simp only [List.length_cons] at hv
      have p := ih (n-4) (by simp only [List.length_cons]; omega)
      have e : 1000^n*x*(val x (w::u)).natAbs ≤ a^n*(11000*1000^4*cost (w::u)) := by
        calc
          _ ≤ 1000^n*(11000*a^4)*(val x (w::u)).natAbs := by gcongr
          _ = (11000*1000^4*a^4)*(1000^(n-4)*(val x (w::u)).natAbs) := by
            rw [show 1000^n = 1000^4*1000^(n-4) by rw [← pow_add, Nat.add_sub_of_le (by omega)]]
            ring
          _ ≤ (11000*1000^4*a^4)*(a^(n-4)*cost (w::u)) := Nat.mul_le_mul_left _ p
          _ = _ := by
            rw [show a^n = a^4*a^(n-4) by rw [← pow_add, Nat.add_sub_of_le (by omega)]]
            ring
      change 1000^n*(z+(x:ℤ)*val x (w::u)).natAbs ≤ a^n*(z.natAbs+11000*1000^4*cost (w::u))
      apply (Nat.mul_le_mul_left _ (Int.natAbs_add_le _ _)).trans
      rw [Int.natAbs_mul,Int.natAbs_natCast,mul_add,mul_add,← mul_assoc]
      exact Nat.add_le_add t e

lemma upper (a x : ℕ) (ha : 1000 ≤ a) (hx : x ≤ 11000*a^4)
    (p : List (List ℤ)) (hs : ∀ i < 10, 4*((co p i).length-1)+3*i ≤ 30)
    (hcost : 343*total p < 1000^30) :
    343*(value p x ((a:ℤ)^3)).natAbs < a^30 := by
  have e (i : ℕ) (hi : i ∈ range 10) :
      1000^30*((((a:ℤ)^3)^i*val x (co p i))).natAbs ≤ a^30*(1000^(3*i)*cost (co p i)) := by
    have u := hs i (mem_range.mp hi)
    have p' := scaled a x ha hx (co p i) (30-3*i) (by omega)
    rw [Int.natAbs_mul, Int.natAbs_pow,Int.natAbs_pow,Int.natAbs_natCast, ← pow_mul,
      show (1000:ℕ)^30 = 1000^(3*i)*1000^(30-3*i) by rw [← pow_add, Nat.add_sub_of_le (by omega)],
      show a^30 = a^(3*i)*a^(30-3*i) by rw [← pow_add, Nat.add_sub_of_le (by omega)]]
    linarith only [Nat.mul_le_mul_left (a^(3*i)*1000^(3*i)) p']
  have h := sum_le_sum e
  rw [← mul_sum,← mul_sum] at h
  have v : 1000^30*(value p x ((a:ℤ)^3)).natAbs ≤ a^30*total p := by
    rw [value_eq, total, sum_list]
    exact (Nat.mul_le_mul_left _ (Int.natAbs_sum_le _ _)).trans h
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (1000^30))
  linarith only [v,Nat.mul_lt_mul_of_pos_left hcost (by positivity : 0 < a^30)]

lemma parity (p : List (List ℤ)) (x a : ℤ) (ho : Odd a)
    (z : value p 0 1 % 2 = 1) (o : value p 1 1 % 2 = 1) :
    value p x (a^3) ≠ 0 := by
  have ex : x ≡ x%2 [ZMOD 2] := by simp [Int.ModEq]
  have ea : a^3 ≡ 1 [ZMOD 2] := by
    obtain ⟨t,ht⟩ := ho.pow (n:=3)
    change (a^3)%2 = 1%2
    omega
  have ev (u : List ℤ) : val x u ≡ val (x%2) u [ZMOD 2] := by
    induction u with
    | nil => rfl
    | cons b u ih =>
      change b+x*val x u ≡ b+x%2*val (x%2) u [ZMOD 2]
      exact (Int.ModEq.refl b).add (ex.mul ih)
  have eq (s : Finset ℕ) : (∑ i ∈ s, (a^3)^i*val x (co p i)) ≡
      (∑ i ∈ s, (1:ℤ)^i*val (x%2) (co p i)) [ZMOD 2] := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi,sum_insert hi]
      exact ((ea.pow i).mul (ev _)).add ih
  have e : value p x (a^3) % 2 = value p (x%2) 1 % 2 := by
    rw [value_eq,value_eq]; exact eq _
  intro h
  rw [h] at e
  rcases show x%2=0 ∨ x%2=1 by omega with h|h <;> rw [h] at e <;> omega

lemma cop (a r : ℕ) (hd : a^3 ∣ (r+1)^3-r^3) : Nat.Coprime a 30 := by
  have h1 : a ∣ 3*r*(r+1)+1 := by
    rw [show 3*r*(r+1)+1 = (r+1)^3-r^3 by
      rw [eq_comm,Nat.sub_eq_iff_eq_add (Nat.pow_le_pow_left (by omega) _)]; ring]
    exact (dvd_pow_self _ (by decide : 3 ≠ 0)).trans hd
  apply Nat.Coprime.of_dvd_left h1
  rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec]
  have ht : ((List.range 30).all fun i => Nat.gcd ((3*i*(i+1)+1)%30) 30 == 1) = true := by
    decide +kernel
  have y := List.all_eq_true.mp ht (r%30) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have hr : r ≡ r%30 [MOD 30] := by simp [Nat.ModEq]
  have e : (3*r*(r+1)+1)%30 = (3*(r%30)*(r%30+1)+1)%30 :=
    ((hr.mul_left 3).mul (hr.add_right 1)).add_right 1
  rw [e]
  exact beq_iff_eq.mp y

lemma cancel (a : ℕ) (ha : Nat.Coprime a 30) (v : ℤ)
    (hd : ((a:ℤ)^3)^10 ∣ D*v) : a^30 ∣ 343*v.natAbs := by
  have hc : Nat.Coprime (a^30) 331776000 :=
    Nat.Coprime.of_dvd_right (by decide : 331776000 ∣ 30^16) ((ha.pow_left _).pow_right _)
  apply hc.dvd_of_dvd_mul_left
  rw [← mul_assoc,show 331776000*343=D.natAbs by decide]
  rw [← pow_mul] at hd
  have d := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_mul] at d
  exact d

def row (a k : ℕ) := ∑ i ∈ range (k+1), (k.choose i*a^i)^3

lemma row_test (a r : ℕ) (ha : 0 < a) (hj : 10 ≤ r)
    (test : row a r ≡ row a (r+1) [MOD a^(3*(r+1))]) :
    ((a:ℤ)^3)^10 ∣ ∑ i ∈ range 10, ((a:ℤ)^3)^i*fg r i := by
  let j : ℕ := 10
  let l : ℕ := 3
  have hl : 0 < l := by decide
  change j ≤ r at hj
  change row a r ≡ row a (r+1) [MOD a^(l*(r+1))] at test
  let q := (a:ℤ)^l
  let f (i : ℕ) := q^i*fg r i
  have eq : (∑ i ∈ range (r+1+1), (((r+1).choose i:ℤ)*(a:ℤ)^i)^l) -
      (∑ i ∈ range (r+1), ((r.choose i:ℤ)*(a:ℤ)^i)^l) = q*∑ i ∈ range (r+1), f i := by
    have ex : (∑ i ∈ range (r+1), ((r.choose i:ℤ)*(a:ℤ)^i)^l) =
        ∑ i ∈ range (r+1+1), ((r.choose i:ℤ)*(a:ℤ)^i)^l := by
      rw [sum_range_succ _ (r+1)]; simp [zero_pow hl.ne']
    rw [ex,← sum_sub_distrib,sum_range_succ' _ (r+1),mul_sum]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_pow, sub_self, add_zero]
    refine sum_congr rfl fun i _ => ?_
    dsimp [f,fg,q,l]
    rw [pow_succ (a:ℤ) i]
    ring
  have hd := Nat.modEq_iff_dvd.mp test
  unfold row at hd
  change ((a^(l*(r+1)):ℕ):ℤ) ∣ ((∑ i ∈ range (r+1+1), ((r+1).choose i*a^i)^l:ℕ):ℤ) - ((∑ i ∈ range (r+1), (r.choose i*a^i)^l:ℕ):ℤ) at hd
  push_cast at hd
  rw [eq,pow_mul] at hd
  have hd' : q^(j+1) ∣ q*∑ i ∈ range (r+1), f i := (pow_dvd_pow q (by omega : j+1 ≤ r+1)).trans hd
  rw [pow_succ',mul_dvd_mul_iff_left (by dsimp [q]; positivity : q ≠ 0)] at hd'
  have endd : q^j ∣ ∑ i ∈ range (r+1-j), f (j+i) := by
    exact dvd_sum fun i _ => dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  rw [show r+1=j+(r+1-j) by omega,sum_range_add] at hd'
  exact (dvd_add_left endd).mp hd'

set_option maxRecDepth 8192 in
theorem cubic (a r : ℕ) (ha : 1000 ≤ a) (ho : Odd a) (hr : a ≤ r)
    (hu : r+1 < 128*(a+1)^4*3^4) (hd : a^3 ∣ (r+1)^3-r^3) :
    ¬ row a r ≡ row a (r+1) [MOD a^(3*(r+1))] := by
  intro test
  have h := integral r ((a:ℤ)^3) (row_test a r (by omega) (by omega) test)
  have dv := cancel a (cop a r hd) _ h
  have hv : r ≤ 11000*a^4 := by
    have t := Nat.pow_le_pow_left (by omega : 100*(a+1) ≤ 101*a) 4
    linarith only [hu,t,show 0 ≤ a^4 by positivity]
  have hs : ((List.range 10).all fun i => decide (4*((co pp i).length-1)+3*i ≤ 30)) = true := by
    decide +kernel
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at hs
  have up := upper a r ha hv pp hs (by decide +kernel)
  have z := Nat.eq_zero_of_dvd_of_lt dv up
  have oh : Odd (a:ℤ) := by
    obtain ⟨u,hu⟩ := ho
    exact ⟨u,by exact_mod_cast hu⟩
  have ne := parity pp r a oh (by decide +kernel) (by decide +kernel)
  exact ne (Int.natAbs_eq_zero.mp (by omega))

end Cubic

namespace Power4
open Finset Polynomial

def D : ℤ := 1819125
def val (x : ℤ) (u : List ℤ) := u.foldr (fun a s => a+x*s) 0
def co (p : List (List ℤ)) (i : ℕ) := (p[i]?).getD []
def fg (r i : ℕ) := ((r+1).choose (i+1):ℤ)^4 - (r.choose (i+1):ℤ)^4
def diff (r i : ℕ) :=
  let b (x : ℕ) := x.descFactorial (i+1)/(i+1).factorial
  (b (r+1):ℤ)^4 - (b r:ℤ)^4

def newt (x : ℕ) (u : List ℤ) : ℤ :=
  ((List.range u.length).map fun i =>
    (u[i]?).getD 0 * ((x.descFactorial i / i.factorial:ℕ):ℤ)).sum

def check (p q : List (List ℤ)) (x k : ℕ) :=
  D * val x (co p k) ==
    ((List.range (k+1)).map (fun i => newt x (co q i)*diff x (k-i))).sum

lemma sum_list {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append,List.sum_append,ih,sum_range_succ]; simp

lemma diff_eq (x i : ℕ) : diff x i = fg x i := by
  have e (x k : ℕ) : x.descFactorial k/k.factorial = x.choose k := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]
  simp only [diff,fg,e]

noncomputable def rep (u : List ℤ) : ℤ[X] :=
  u.foldr (fun a s => C a+X*s) 0

lemma eval_rep (x : ℤ) (u : List ℤ) : (rep u).eval (x:ℤ) = val x u := by
  induction u with
  | nil => simp [rep,val]
  | cons a u ih =>
    change eval x (C a+X*rep u) = a+x*val x u
    simp [ih]

lemma deg_rep (u : List ℤ) : (rep u).natDegree ≤ u.length-1 := by
  induction u with
  | nil => simp [rep]
  | cons a u ih =>
    cases u with
    | nil => simp [rep]
    | cons b u =>
      change (C a+X*rep (b::u)).natDegree ≤ (a::b::u).length-1
      apply (natDegree_add_le _ _).trans
      simp only [natDegree_C,List.length_cons]
      apply max_le (by omega)
      apply natDegree_mul_le.trans
      rw [natDegree_X]
      simp only [List.length_cons] at ih
      omega

noncomputable def fall (u : ℤ[X]) : ℕ → ℤ[X]
  | 0 => 1
  | k+1 => (u-C (k:ℤ))*fall u k

lemma eval_fall (x n k : ℕ) (u : ℤ[X]) (hu : u.eval (x:ℤ) = n) :
    (fall u k).eval (x:ℤ) = (n.descFactorial k:ℤ) := by
  induction k with
  | zero => simp [fall]
  | succ k ih =>
    rw [fall,eval_mul,eval_sub,hu,eval_C,ih,Nat.descFactorial_succ,Nat.cast_mul]
    by_cases t : k ≤ n
    · rw [Nat.cast_sub t]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
      simp

lemma deg_fall (u : ℤ[X]) (hu : u.natDegree ≤ 1) (k : ℕ) : (fall u k).natDegree ≤ k := by
  induction k with
  | zero => simp [fall]
  | succ k ih =>
    rw [fall]
    apply natDegree_mul_le.trans
    have p := natDegree_sub_le u (C (k:ℤ))
    rw [natDegree_C] at p
    omega

noncomputable def facP (i : ℕ) (u : ℤ[X]) :=
  C (((13).factorial/(i+1).factorial:ℕ) : ℤ)*fall u (i+1)
noncomputable def dg (i : ℕ) : ℤ[X] := (facP i (X+1))^4 - (facP i X)^4

lemma eval_facP (x n i : ℕ) (u : ℤ[X]) (hu : u.eval (x:ℤ) = n) (hi : i < 13) :
    (facP i u).eval (x:ℤ) = ((13).factorial:ℤ)*n.choose (i+1) := by
  rw [facP,eval_mul,eval_C,eval_fall x n _ u hu,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, ← mul_assoc, ← Nat.cast_mul,Nat.div_mul_cancel (Nat.factorial_dvd_factorial hi)]

lemma eval_dg (x i : ℕ) (hi : i < 13) :
    (dg i).eval (x:ℤ) = ((13).factorial:ℤ)^4*fg x i := by
  have xp : (X+1:ℤ[X]).eval (x:ℤ) = ((x+1:ℕ):ℤ) := by simp
  rw [dg,eval_sub,eval_pow,eval_pow,eval_facP _ _ _ _ xp hi,
    eval_facP x x i X eval_X hi,fg,mul_pow,mul_pow,mul_sub]

lemma deg_dg (i : ℕ) : (dg i).natDegree ≤ 4*(i+1) := by
  have est (u : ℤ[X]) (hu : u.natDegree ≤ 1) : ((facP i u)^4).natDegree ≤ 4*(i+1) := by
    apply natDegree_pow_le.trans
    exact Nat.mul_le_mul_left _ ((natDegree_C_mul_le _ _).trans (deg_fall u hu (i+1)))
  exact (natDegree_sub_le _ _).trans (max_le (est (X+1) (by apply (natDegree_add_le _ _).trans; simp)) (est X (by simp)))


noncomputable def newpoly (u : List ℤ) : ℤ[X] :=
  ∑ i ∈ range u.length, C ((u[i]?).getD 0) *
    (C (((57).factorial/i.factorial:ℕ):ℤ)*fall X i)

lemma degree_new (u : List ℤ) : (newpoly u).natDegree ≤ u.length-1 := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have := mem_range.mp hi
  exact (natDegree_C_mul_le _ _).trans ((natDegree_C_mul_le _ _).trans
    ((deg_fall _ (by simp) _).trans (by omega)))

lemma eval_new (u : List ℤ) (hu : u.length ≤ 57) (x : ℕ) :
    (newpoly u).eval (x:ℤ) = ((57).factorial:ℤ)*newt x u := by
  rw [newpoly,eval_finsetSum,newt,sum_list,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ 57 := (mem_range.mp hi).le.trans hu
  rw [eval_mul,eval_C,eval_mul,eval_C,eval_fall x x _ _ eval_X,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.mul_div_cancel_left _ (Nat.factorial_pos i),
    Nat.cast_mul,← mul_assoc _ (i.factorial:ℤ),
    ← Nat.cast_mul,Nat.div_mul_cancel (Nat.factorial_dvd_factorial hi')]
  ring
lemma interp (p q : List (List ℤ)) (k : ℕ) (hk : k < 13)
    (hp : (co p k).length ≤ 57)
    (hq : ∀ i ≤ k, (co q i).length ≤ 4*(i+1))
    (h : ∀ x < 57, check p q x k = true) (r : ℕ) :
    D*val r (co p k) = ∑ i ∈ range (k+1), newt r (co q i)*fg r (k-i) := by
  let m := ((57).factorial:ℤ)* ((13).factorial:ℤ)^4
  let f := C (m*D)*rep (co p k)
  let g := ∑ i ∈ range (k+1), newpoly (co q i)*dg (k-i)
  have fdeg : f.natDegree ≤ 56 :=
    (natDegree_C_mul_le _ _).trans ((deg_rep _).trans (by omega))
  have gdeg : g.natDegree ≤ 56 := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    have ii : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
    exact natDegree_mul_le.trans (le_trans (Nat.add_le_add (degree_new _) (deg_dg _))
      (by have := hq i ii; omega))
  have ef (x : ℕ) : f.eval (x:ℤ) = m*(D*val x (co p k)) := by simp [f,eval_rep,mul_assoc]
  have eg (x : ℕ) : g.eval (x:ℤ) = m*∑ i ∈ range (k+1), newt x (co q i)*fg x (k-i) := by
    rw [mul_sum]
    dsimp [g]
    rw [eval_finsetSum]
    refine sum_congr rfl fun i hi => ?_
    have ii : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
    have hqi := hq i ii
    rw [eval_mul,eval_new _ (by omega),eval_dg _ _ (by omega)]
    dsimp [m]
    ring
  have e : f=g := by
    apply eq_of_degrees_lt_of_eval_index_eq (v:=fun i : ℕ => (i:ℤ)) (range 57)
      (by intro i _ j _ he; exact Int.ofNat_inj.mp he)
    · apply degree_le_natDegree.trans_lt
      rw [card_range]; exact_mod_cast (Nat.lt_succ_of_le fdeg)
    · apply degree_le_natDegree.trans_lt
      rw [card_range]; exact_mod_cast (Nat.lt_succ_of_le gdeg)
    · intro x hx
      rw [ef,eg]
      have ok := h x (mem_range.mp hx)
      congr 1
      simpa only [check, beq_iff_eq, sum_list, diff_eq] using ok
  apply mul_left_cancel₀ (by dsimp [m]; positivity : m ≠ 0)
  rw [← ef,← eg,e]

def conv (u f : ℕ → ℤ) (k : ℕ) := ∑ i ∈ range (k+1), u i*f (k-i)

lemma convolution (n : ℕ) (q : ℤ) (u f : ℕ → ℤ)
    (h : q^n ∣ ∑ i ∈ range n, q^i*f i) :
    q^n ∣ ∑ i ∈ range n, q^i*conv u f i := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    have h' : q^n ∣ ∑ i ∈ range n, q^i*f i := by
      have t := (pow_dvd_pow q (by omega : n ≤ n+1)).trans h
      rw [sum_range_succ] at t
      exact (dvd_add_left (dvd_mul_right _ _)).mp t
    let v := fun i => u (i+1)
    have split (i : ℕ) : conv u f (i+1) = conv v f i+u 0*f (i+1) := by
      simp only [conv,sum_range_succ' _ (i+1),Nat.add_sub_add_right,v,Nat.sub_zero]
    have eq : (∑ i ∈ range (n+1), q^i*conv u f i) =
        q*(∑ i ∈ range n, q^i*conv v f i) + u 0*(∑ i ∈ range (n+1), q^i*f i) := by
      rw [sum_range_succ' _ n, sum_range_succ' (fun i => q^i*f i) n, mul_add,
        mul_sum, mul_sum, ← add_assoc, ← sum_add_distrib]
      congr 1
      · refine sum_congr rfl fun i _ => ?_
        rw [split,pow_succ]; ring
      · simp [conv]
    rw [eq]
    refine dvd_add ?_ (dvd_mul_of_dvd_right h _)
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih v h')

def value (p : List (List ℤ)) (x b : ℤ) :=
  ((List.range 13).map fun i => b^i*val x (co p i)).sum

lemma value_eq (p : List (List ℤ)) (x b : ℤ) :
    value p x b = ∑ i ∈ range 13, b^i*val x (co p i) := sum_list _ _
def pp : List (List ℤ) := [
  [256131554051623491625470105221540610048, 1868950627556579915945198466915247325184, 5702036464330418095113813919472019308544, 9538373581105256770140470599117531250688, 9291406286389998749810788752079416459264, 4932815488382815690117669331812434837504, 1188411673267654866511189943804460269568],
  [-382576179378027129628659666969868369920, -2520845459578052240288427303723350360064, -6684369967121446884015164337713471029248, -9209549049833603997094778442310326681600, -6654930461884365656326617938482251694080, -1859451566942484458509359876187782905856, 80491070314433748865492823580868608],
  [221787152182323107105496280070776160256, 1338527011267366284348831361682849660928, 3181330021998035746889910488447679725568, 3844637343273944088672320636810969481216, 2350095731347082510072152023119321628672, 457067842291390810284217086556439052288, 366230427275657729802240],
  [-53781485740503999573009849359688437760, -280752005039749973538030903196501622784, -553486838070830164934951637827423207424, -521154695879543121525663100607677169664, -214260596498841317416758723801120129024, -530565460941996332236800000, 25338839040],
  [6525816830346779550813525475938485504, 26147229473579227871385159248816176128, 36078718968302899738306874558163864576, 18903782100283687749929144316108323840, -65624518618730876557291372024832, 3107222849701888],
  [-635008241656626095348099042821715176, -2093675440172186431373381632325131948, -2424386600290136278178916648893592128, -1223672747079349628855394444824027456, 351720122939063937152, 9616],
  [27619211720025134123442499527208668, 76902725678598650086724390384705280, 56857864961120942897822303615751540, 4140170445029810495849646, 67072],
  [236216150478706291109327684711075, 355611262678995902531111807897020, 161829430362768698638733383855, 890667144722],
  [-78053657743651161804709495360647, -151854168258591571971901552153574, -79846467127366819, 3],
  [1370266932851106830555028414408, 99367508142551434100, 453123],
  [-211084965240427741724910514, -3407942066],
  [-101349728527730],
  [367]]

def qq : List (List ℤ) := [
  [465935313264159584203183305161135062253568000, 3509231877981694668472131195475571823869952000, 6108106026501961790424278916509114352795648000, 3242804077699533988563252609784933181816832000],
  [-695953892311053602185735516676561798430720000, -2881276660809049533909761363216020172439552000, -17877871901117945341831991169692764005728256000, -176683756433957158136512845284114612053082112000, -707576823239392166408983701134830731012341760000, -1283967996437002179306268802717427600489185280000, -1077458780423222942738497572164681108375470080000, -340494428158451068799141524027417984090767360000],
  [403458553213668522213285920483750682525696000, 1216763538449731352040327434276487494565888000, 29666089036252785352179636640179025061216256000, 1527961759649850588555390460145838104971051008000, 28197788040916407360008537979877017978446807040000, 229151182913917863060305250243909411336030781440000, 977416706043734912759506285845452523280835543040000, 2401366749137297938391209047789938478262612131840000, 3525565892543082179227713108408599307916400394240000, 3056808021903996043266179594072953837201108500480000, 1444794531823720949363475542378157631005838540800000, 287150301080293734687276018596455833249880473600000],
  [-97835245247694338223251542216443229340160000, -207061715827867132727535022601974624152576000, -39409225255556468940160964920249178301413376000, -10786879497111200809885758963932687158930870272000, -729842913086078848699876261469159529712643309568000, -18087801891934303431653241933846191709079794155520000, -217720337821867039579349582427522018171221453045760000, -1490570174613051229602117753615833445065195177902080000, -6360518155171251042872046130236029873861462725754880000, -17841966108172645862612066569579904127145370273710080000, -33828577614744705541838292155746848094897844099481600000, -43673081617760904382989504337003133523860492648448000000, -37864271968748388261811070837323781214615826857984000000, -21108949838050637049554553273534509196079261129113600000, -6840748770864654257532486092581891588725455978496000000, -979900402436502369620329413460405530965217116160000000],
  [11871276541504585350373654531416597442464000, 19085606079187482174188407478389862648256000, 48593592480438746400775289230598065063892352000, 73211073767868217237822942963135932853360290816000, 17037576988410126960559379268280865215804906027008000, 1150957417231634895705544632209498393406365556480000000, 33389301220575894556038984545645966297564459478773760000, 516038646826467892527432390699291133683455295030620160000, 4826313048206538362017421513437396140587725634104197120000, 29587438627576845313907870619235546738999462723821109248000, 125209467612697182028065176092577064668002606785932820480000, 378207881377123917775639108500115083771435241420656476160000, 832121361052660433696694475763384230927828793178099548160000, 1346334866122537384245780276777328334608916605970342215680000, 1600994529899720880330311912901155199546974465414871908352000, 1382666109714780172201508431780029233429536330629890703360000, 843756305120588934771954031244696935569923899560107704320000, 344918639164617595712435440831469451352955265286794117120000, 84756868799589441832673186914170575603593507322682408960000, 9466127188218904404692846042064437495981278481684103168000],
  [-1155159367603609945700110671273052619541000, -1681972317975218155836235866714769442230500, -59251078361092649730709600792360116222273702000, -493246798907006257042581314747339164020833659938000, -386464910957461055755002266640192422433537252114768000, -68093517249825828888546875288323871647220884759744608000, -4459280991326052152900819766560568743208396765046198272000, -142724103324674222382868771184644066004583264648482631168000, -2624035828037633981313475234412552995118021679944904407040000, -30696732626494945407599286980089962463657216323767808958464000, -244595790457172241193102027878846699249034298046003409723392000, -1391284151357291483336615920523014504406296365832455619903488000, -5837708920553622333962465179617214143342095843246203331346432000, -18485177314551629444294152896043184508423767681872450856288256000, -44846777656876260842723650179438422369194973399739228704735232000, -84097931956242612609776348409171702637119602657172470475522048000, -122262325098791918086180902850554711321135603386149129464840192000, -137399727425631858107174226969765714524581369493436563485360128000, -118196457563115780688370652169666798235940653316478094593228800000, -76368573690123125905817772093229091732843366117176145256382464000, -35861801390970097735592620478011541831907974802364486020759552000, -11553673678371060955541148237890135548606755391679833967689728000, -2283738004395459503886472197485961764322322441324265484582912000, -208825179554396739951441671423855177732479400906473705832448000],
  [50242798520190722112307336952433468175500, 158470649383411292274191478626381267975250, 72181246754348133700656202434879239748168409500, 3318730476750210782982697677426798721787782315711500, 8692899584739070796760925188209552707408198806371484000, 3921569838001949680682363407736357722416928300597678410000, 562066112501072445318460034400538563710906850919600459692000, 35695778840275329778819102861527747614703217074314154017976000, 1222033049179098417220394404974979562976920328349036011742368000, 25532395831429976074129185665913833653355950713595840506830208000, 353781516688975039848669175006721239719016619497474294273854720000, 3445149133780579579593076116357808472634910135646193126569361408000, 24582484800245613562670084883247941069634794580129023918411177984000, 132512544449141338313412963558775735196683372038011666037312970752000, 551931287049449605621314369403688576087844504833916053732613169152000, 1805768342402111457198528864419765981017018108579967472118331781120000, 4695130631319496140348057080635112788497180442996357051519874629632000, 9775434761188530085525845610550217650524820056174856608304696918016000, 16361597022650023127700669638701577531343713567106347678355145359360000, 22021823469864698635729029503801057819568509980904196273389489356800000, 23751193114184286458794308425383826920844995341705660252787593707520000, 20362267279225678616683084644285701740142152244127644325663303794688000, 13684824019734935652446442213020752531186583897934912705942440116224000, 7051102310420309290895509288939690817055878205428470847778028781568000, 2687962365027188233066122297580371697006397901170740176517312020480000, 714057154380698858350935926033659632914364106762149071165168025600000, 117990349707540958273571493303848556229064240684060817214773657600000, 9129699424498043668074645413261736419438081719298273840411443200000],
  [429706704739576581814255724450034309375, -14272143069584843295939730368855866822625, -87927256745202881266945281719293923580822166250, -22324140361506005984939903047224668183020555349736000, -195044626822518212318445200217236150444462195960295870000, -223522418804656720559619333791410551153479841015701026926000, -69049783667945661847173002435942549704556874798731815998498000, -8504371263738617576648510049360102082829504214000079790747190000, -526041383199625082724896266110990640393168532760340206082275672000, -18913798480856280313071247421671631582077713007799218005211780548000, -435965649313356985356637694907957786305163968594829972579574185264000, -6899596548503469478872873143422174476087575332756171744231905795312000, -78789762433041508993304469555121576871863109459464001074493944589952000, -673637596926093763667062602524862226830535922420162298370423938611712000, -4434320642329966671946261649647556690171773424639134175248378085432064000, -22958881279383266723382046407472281769870960618925448346559911673880576000, -95040404823778354545964852925777643756848365070481959234960758673461248000, -318495177218089558341128038164080619304061935312607945440171826669273088000, -872041037550680406277811687661912253074629250509897804419608771578118144000, -1963414007689470251289729245603557319964795066207741799141343509170880512000, -3649601321603345807513696926092583344841762863765316364683616821752889344000, -5609430137111687572536535547612846712135076598639292972927888935808663552000, -7122875745220303995898605394672906402684521078829539856015114030068793344000, -7445975752356613791227742531031608981333791518778944661716422396956639232000, -6365356880802075421466354692187654624143001175321646753009610251252531200000, -4402923875946564597082989909822715367572786640754147537588093524430028800000, -2424976310999482548778469491261401082479969657315706156587377717202124800000, -1038175240076462116105431838857870462758874263559515476654790307269836800000, -332898125640288194225631935840424452447731534714259330345262799178956800000, -75207227298319258511316678597081743441927145059482608840589591550361600000, -10673092878990188430446635681856748305113932243220400191414109995008000000, -715611323099587159382363360723275400423027164661831502289327620096000000],
  [-141989360142919419717992160747936973875, 1036936379534181870104218331382961379250, 107107708439649940262874444004742582094356604000, 150161467067336642589285155170102504975083921325467000, 4372990337913863300852208856473296927847880070179055136000, 12688961536852116626412262981861067999131836983263571118727500, 8383888339376436340734787712772968036402154921320324574668631000, 1977251714577623126290731739202979973479818277316809111527563257000, 217113031689757472939148886193979986186729784092563239361639107247200, 13136186758232697936440033940448651580950967487359022370233225273745200, 490273113213805182799796933867542466163831347020377828476642344130244000, 12216416066600457304575597087562082951430835892919306616804778145420486000, 215240951744781376308769328803152870252432111036286254203203571923738632000, 2798993179320407160736613484855017604740795444390332341788235428871484058400, 27757858586017208992208737915051226003316029757062125876855948127372947454400, 215329597664002703783909307926199980936543405164351665529785360042873500652000, 1332932420556912370529479916018115367870520415338208711850095298124724428352000, 6688529356871461126519269763161905215555322382117075820956899884601921759232000, 27546346631292313342210133727386467445897324497560940967752734083192013110784000, 94022243987334698324059464815615739563713622586478535264784149754212123523072000, 267960126335525321158790184933882793459923022382404306730642233919672200519680000, 641162495736470523927164282931913364140704855176637662606101702389480219009024000, 1292817910384075784338458211707537370473736437142062294129162662778596479893504000, 2201206392545214654682168755419333032327924545188279890810054231345903472836608000, 3165894097296193818953364559317625478297459127301243431724008935032097662304256000, 3840992584270766483107535890838841907202386044729788074471497437307397983436800000, 3917971596702316739455726418576293661619717114692787970830056634568214996582400000, 3341370091161278955387101613939943152826041455101559810038723640578194957926400000, 2362574911732430029326471341928345177665971428883433974540991678744269475020800000, 1368314307387000493097964579876351507008971675780200267281099759726559252971520000, 637979846405192120933423127406241582217640484231374845452799578407178757734400000, 233520136215867936403161469889139715904644041565398305668651032590940949708800000, 64596356514052945527197359065648355744743486672049202748868018321020577382400000, 12691997063803184489887486246524982684132697100736832210695619411128300339200000, 1578160866574530111781485301034203190925728632318707729698916842497470627840000, 93340333232567858107470562354146521655610946372604024052711119520373145600000],
  [2492686834222769713133416064359953000, -61989642338013364296789611722281280500, -130472146722519434966409296108490111620231942775, -1010040573068643399202732345189351868488454711431900425, -98022472678560363684663227963356666798732490796298423510650, -719183305271772009275760776452130540993829245861781729056013750, -1012435457737490890450678481709882461189534498074183839488737656000, -453967590787472189104489970190888287769026863117400148725977127305200, -87555620510237384418987133010615583239158920486624968426497967597664600, -8790208242470767628242255004884740866767372489922231900053459919624828400, -522088718146639282825375147789259038478976566783603011524965597868879666000, -20066552459616526472581322303411089881079577199230111138513916089769282627000, -532696530559141312160856240117009919208050564380865747817218685642312448619200, -10254726920457246686274136320150771404357086502595379119702183082366749076440000, -148594880340985510873413767501168507842360569678100260605523399708881645544520800, -1668617136584328508135180877183513703666030818604283903436476600618032332853606000, -14858995313473832991398617946708830820259690436534317422880955869848636211039336000, -106884283973563319374160810766668499233385705284527261273531671072198578060796036000, -630364342031460237775091409597611026201028122971896721947226803398649513747546160000, -3084975963164741358596824859563155024712969152952642570995071619362883837664536144000, -12650854257771137209866297805669027922659013239324663214513712485368513120574238336000, -43811167526858380791671665854388621644033697487002798038532587969019355578299137280000, -128919951936727815220621834144985163568692656791941575758683974159009257133293541376000, -323869283802731503412896608581897945914871412998370560035665909787341684086261210112000, -696957775334936987435046814060163115129100271277401365688909256954821782565363908608000, -1287556526863554053399856906059388376134260958241810476296674714496019578252802048000000, -2043907823890078003983813433545948034918184573424377516128905969560281255436729057280000, -2787212972991105994558974552129474196853613010662340220085579865211418725057564835840000, -3259899836296298820428243369768738009684143600211648474374099848391836088942594621440000, -3260195043288169410472512762934392697077295303180186979102395266708662912416555991040000, -2774802368752443578274630368381244812071306177188262207660699738515434859169539686400000, -1996248655565122042139174520966045416710631882475793162551214378863393133206035496960000, -1202498949914600689872918429995648604522180605542306750314883550320468058211593748480000, -598665534181921466660946433416622237920290262724299009820958875382497256829993615360000, -241905141786284289363024482059489299932003680648094473976667083449781805538282045440000, -77309908939080752422032100076755373742115110213646101819398857201101344964870144000000, -18799782365775837991444644285605286992119499736702638672869422091722372050583552000000, -3267601521017405512005151019332658338811602836864860122537867642827734480899276800000, -361501885603971186660973799615719316459992866533378504325068221423635296314982400000, -19125067326950900845093150616005903619948992380108949812435765603982893278822400000],
  [-383989937392993115665327838780250, 3966822090860939765817954051670229250, 158933292871281338292504809486503732172950033575, 6793890038708415762399287132993797092168236539466581500, 2197068358541075709681566012933682833807018392057830937603050, 40736151046007039406345986226258836683304445959190939024005301750, 121951054735178857645695452094422475202056992638643733708393442648800, 103548163683776276627916041075981092504440587175125644795145523199592700, 34852195302242833571522893139094892041005822457893570810942221048722992400, 5754119958876653448674695698648578553237281079120146346851523654952341325500, 537698557639812235091741156584655465870392913449940414016475549070764957953000, 31441321166477738780014546558254109635128814423925264287473533085811441671965800, 1237483182946663854697143279137214060449128233970620703902268142539314650780199600, 34621966891982997111020536683112528629794180756684348658153713371517407884499662600, 717960151765222572819438558957710227752959095779351789519144304567312267554580738800, 11402123576980215825104971239915218128112320465910867165151165446277995741722922940000, 142329375748378822413460756699297691247278949549215950868842088420577530889594089973600, 1425991623449208938112301132925931979648891566397647781182844496000830177562304830014800, 11664086438538361595589911154199964504853009742960029947391654782057982484304793697000800, 78988189628930293755847743205358251242836613312311438607354674447711826295401570431781600, 447970837861032286626753741702909430795862589473977614387385864992377070749100897952224000, 2148022995375829597185379196492001574692355597797819735423960413509474146702629811009897600, 8776626133312400480570127415087786375481106689795218303273075260321004546677759113030956800, 30753541923426154858279939762501621044653523395015500010802548199789725994429220225754572800, 92893191087603219212122382611101373343535480558143604840280435944284467367134066732476057600, 242861664458927914270200615891775476488813381262623104326127754019762358353899742016558080000, 551252633702935084132290134218815379709293323488181436457009963683480186715665006379096064000, 1088633636689612996674736497738244008534175843653780076798688522958187271048970002852769792000, 1872755409260209906732355095221513301704098534317480907441101409535281683374738922997071872000, 2807268654137240489157140903650852374095773450014840746283362923092889664945641140350951424000, 3664532144499738855865004812339545161530043924925626304993370049733343783262123448723456000000, 4158869759690687973111082029286590770257755612501966179839417915064914121029698347051888640000, 4092201966962622488663523246118735963444957518741574671221597521087589357964426932417986560000, 3476972960442963709672000700711205318207631139423145096232536774685456427974659082813440000000, 2536677406710889001954313504116621511942377991063742413274428790620431685252636828484239360000, 1577081270133048272637511105736090877071613145018843680816442687767708636032838515325665280000, 827106531709637208939752904827054470423429011555013714360466070093643198603268364089425920000, 360963917289290388859463418552571764923349412646461067277997317334608592525212958096097280000, 128663894914751752426536371442580352357728945656107187857569263132153428067846339868753920000, 36483560314815808651714525806658377461831898636730118158943211820861630032717837395558400000, 7913977800989865708301053034204210917035387133309727367711665181787540409490824652390400000, 1233135446883918017269086598649613903557397944870887297287989159153705620421679356313600000, 122867957304965402903027197694952915709940911921845365640425738656299835352618002022400000, 5879572565415269429639384423178257343133869715875979445971488731503536230039656857600000],
  [-184367824908006836250, -264429206728236279436849334115716100, -193602942822442862293234764598256167220434181265, -45698094803118438904529925828141242729439585927520748205, -49243931335903831603136971930879236778587669509529860593262565, -2306812878295854101886676273631175889991842249819076824117710673725, -14671884041537409624243234885175061228694788809256013365392658311341960, -23537747431343010538028016398975579615231634171464361764615666002861863660, -13771021918298018205461723904555931036020066348691263857003281215899957525670, -3717301222886329682923000847941760242994279301776204081770264264486218053547870, -542339959457666233101778313923634517483070375025565204086771848345145989088639100, -47791117289762533725464712560216618072357249123400493588355162089446108769885068900, -2757606664975552391321661190435161246308721838569019525638027628267782136775237974500, -110682418180648535357114795204471824064658511585878176130322433943213762283531602297900, -3236792563892391472479488353618640222181172494828560332812500353998704806055975758282800, -71514280537117104481245411882146651312986316982524804457174798152279903335336667724798000, -1228716891375478739861982688101125001507563612197588902934361390063202449010244811268398760, -16804217091578090921120636700709804222827975584265677290018801758473753798457118415758759080, -186452004554094134908962013339907943905745466423954603182201238546893642887575138524126539280, -1705004002439273791544708890050939424600467590101134830410922425166767086558820608568231858560, -13018722202233091788315618391932017890752321998988071965901604891167916953675688988341294499200, -83914779915598888605726617029912721764327930981174618653490016255165847592683187617827617845120, -460798738704818918576345941383181334970554375979957783765658038814602678681379018089001426680960, -2172308427681125664271620086121694271057709616034172223859757260987487153565609049735043793541760, -8848291588554986460759713535339298021644790276496169986402556635538055955768201657665889287672320, -31307281724635205485401341381197066657168397745406959449422119251143582010562784481993907199968000, -96646532460955029232438260709591173234135117752632083353463612314003676924762000105644541349248000, -261227421445376642514423176611962127956959032981318815207434085227230072709499284197115405184768000, -619926801375203640569154813242288670717637769709834226660411130439780166366285424690060396014080000, -1294289197011025120690008707321454526029078141064614059363872002192178573811630489391443618693376000, -2380491867100336927935967618724262238651857614384771830334987824529093523988733121593600228759040000, -3859409481804568925805665078975878668030895323109586086894470927934703135547859826369349837569280000, -5515215653976746796108654834847489855453069445917478113526264027126318847429034549663709227929600000, -6941292326473121494945011658793832954853213691597135884738865388263794227755569545611166773698560000, -7681701689045131153717305289496532317065386239105146588396388606475508252135358728031108504862720000, -7456439453983507029144761486060997300826439160475615321137775974679562014759561729977821771366400000, -6326107425003622567547650597460120640536988674248537138533200593025151863113380623099257580421120000, -4668950561241325006381366599768081054542355264546039237429575719029813905814785168502930509660160000, -2979053306960162824897473825181450313988372706176932002903746271800653359480838911619909151621120000, -1630002286479057044682267562182748948021477661998574492724971902805476354740911709038296222924800000, -756721994091707823159602007224887245660880743253347819764547888763732281144404107979122959974400000, -293909625268729262339502207340667122778200699251203799887428705534609072613887453531018887168000000, -93702083026003778204601857929731153761417451255752408318291215358112216295068825553676638617600000, -23875304732649717477430924666312025289247179593722055668555024700435123379716597567985392025600000, -4673967817171433598473799837607826023901280365880972919810330131118679053428800997241651200000000, -659928367963718482388815588069444111288475278091898805535275158852021639414002702830534656000000, -59808477938503594032055616201884283388733916813837759484590046114737100598934837894578176000000, -2612449003079115884342944749066266935520040032448771376361937013954932970797829007081472000000],
  [667618875, 17628613781882430920311615518392540, 235835417430095866742451768850386935057311163495, 307381449869530889838491580681166484324956820520135597960, 1103720815619771573487747152217993260166159978799487218078357905, 130617689463808983268201466956562005405568606011634340783249737437350, 1764179225793188673847427322854948506933040443637931840014704474234166322, 5340702293726602915550848405151420208964766125351436293392307345182926525146, 5418333886720493528336915900346725663882699259921760976068921419295561602823726, 2382333140514098875802947775914906941486109982786379374770647996569420656426471212, 539849092750427870476786267483561867784867148239559012442245961279017115070780764320, 71217496838848702058379704750110892081420223813486290999196572716522604011829611059252, 5976436527391987256876660220266275914693184778757003544734830228540116428323604099685236, 340927159947087759590221789347133504934206714881384181224433737941042356398779133780034296, 13910758268595246677713317970981484476125557449079887850785330397173891416453208343076378792, 422489353592700274919315559144457380885481697219604066551884954841520399251666710775039574480, 9859221974483154739722724989252374481603665384159458037230424166086314492889178147683621455752, 181375233316242933767463399763364333333057149623742221568863790662425370998909520440456514803856, 2686262480911931363872666430440657827513900966255618661434324466023843250908119155819416166377216, 32591666750569342828629861366472591725060901669635989689711198862941182281936437379693093572917792, 328668109755981540858830677094327623358968402505506156316569931277418216609553922320945275996429440, 2788706979927431850810378174636341950402787718948213426023505197921361222295319241486112104156433440, 20115202167355034018234460896441208273220689270788806697349028455074668806512457478708534350008043840, 124430101594174876842278562053721316322242358814486290406137657941471757068121177696068915415373541200, 665027966166044855345233919593360611226816252728274329588365387793507777370728926212932259294678980480, 3090417686862119968650449736444326132386520005666963488890089133718543149752835049721438200481849416000, 12554194510933700133857703269763706002891132126556158623826958647373941540426560823508485791493533904000, 44783797095326449358393563680560832492045005093882101755699737503841919639746766804292060795538299956000, 140816831088959207797919220267621072760845343114752143898877823717107953343130205209741976384829670928000, 391505392768211604704907410094213837916922423192669222201167623116740822271504791152299449044865552872000, 964825676632257999821915087381332119562757867622512536225425317736530102096737426402100974699474133040000, 2111610086464428333321124820410041403302689719076816711213068140712379554532826676401066329434709120820000, 4109761375266408640547571779197609667589728466629688102724739500611880856011016364193551748988988105600000, 7118775451597268668310268810450784541019227935060520552040389136435648302120141808638804452055350709760000, 10977176042079717717454683979487642724812867876308818339870493772858928589923635505676157996941570621440000, 15063984659584194984913765410492637313619187207066792540071569691959270673398046224778375905070333480960000, 18380750529652897291593725825503514329247322871031421254202661817043474805106049381481568534811534458880000, 19910972495666602971022186068304599847626391749539601316252964015353594140635974830690842264939973672960000, 19105094096481970384634621940618062743385709535533319394745590750764763423175505539557514878750706401280000, 16188262367314553353325990436590005241624540125666229080818751285793354260174693788308368748174509178880000, 12064112474497415858594480531578761795705661852864852657778576479418024129595122736040787589068803276800000, 7866471655173573949509112235631692311592298126748976871902949347967296883038905669509945309058144665600000, 4458323064676033341776985417600923163961183814545265547019176275156272722046437598532904389199475507200000, 2177615298256559537993482047131772947719551763381800969626462865313413873469861080896213314298078822400000, 906667559328706276092396327708790151971273521973719297564422165093550352004715527882285531008786759680000, 317196966477570424732131103895399487933286849653869921654535500872846521580098077510427472132728422400000, 91459834474739327193933530404485537678720240865603440917788240245420855745635331834897109125536153600000, 21156653223812755334255366860600456044551932155528846700067956194399005698431984995573126749854105600000, 3773545708730158974398937846790899435871928188694295884482784707625678438134085995710080100178329600000, 487059605345207013641376162777228259700839337220164542425220783317047149044649788675328051500810240000, 40479886884425040597370273157736535481607421776695027982556245121807258115539340973526763962368000000, 1626321883829095490996792671025652635565285515082382517863480101301150569050198112586885496832000000]]




/-- A certificate for a half-open interval of interpolation points.
The interval is split into small blocks to bound kernel memory. -/
structure Checked (lo hi : ℕ) : Type where
  spec : ∀ x, lo ≤ x → x < hi → ((List.range 13).all fun k => check pp qq x k) = true

def certify (lo hi : ℕ)
    (h : ((List.range (hi-lo)).all fun j =>
      (List.range 13).all fun k => check pp qq (j+lo) k) = true) :
    Checked lo hi := by
  constructor
  intro x hl hu
  have e := List.all_eq_true.mp h (x-lo) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hl] at e
  exact e

def joinChecks {u v w : ℕ} (a : Checked u v) (b : Checked v w) : Checked u w := by
  constructor
  intro x lo hi
  rcases lt_or_ge x v with e|e
  · exact a.spec x lo e
  · exact b.spec x e hi

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part0 : Checked 0 3 := certify 0 3 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part3 : Checked 3 6 := certify 3 6 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part6 : Checked 6 9 := certify 6 9 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part9 : Checked 9 12 := certify 9 12 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part12 : Checked 12 15 := certify 12 15 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part15 : Checked 15 18 := certify 15 18 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part18 : Checked 18 21 := certify 18 21 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part21 : Checked 21 24 := certify 21 24 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part24 : Checked 24 27 := certify 24 27 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part27 : Checked 27 30 := certify 27 30 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part30 : Checked 30 33 := certify 30 33 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part33 : Checked 33 36 := certify 33 36 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part36 : Checked 36 39 := certify 36 39 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part39 : Checked 39 42 := certify 39 42 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part42 : Checked 42 45 := certify 42 45 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part45 : Checked 45 48 := certify 45 48 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part48 : Checked 48 51 := certify 48 51 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part51 : Checked 51 54 := certify 51 54 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part54 : Checked 54 57 := certify 54 57 (by decide +kernel)

theorem allChecks : ((List.range 57).all fun x => (List.range 13).all fun k => check pp qq x k) = true := by
  have total : Checked 0 57 := (joinChecks (joinChecks (joinChecks (joinChecks part0 part3) (joinChecks part6 part9)) (joinChecks (joinChecks part12 part15) (joinChecks part18 (joinChecks part21 part24)))) (joinChecks (joinChecks (joinChecks part27 part30) (joinChecks part33 (joinChecks part36 part39))) (joinChecks (joinChecks part42 part45) (joinChecks part48 (joinChecks part51 part54)))))
  exact List.all_eq_true.mpr fun x hx => total.spec x (Nat.zero_le _) (List.mem_range.mp hx)

lemma integral (x : ℕ) (b : ℤ)
    (hd : b^13 ∣ ∑ i ∈ range 13, b^i*fg x i) :
    b^13 ∣ D*value pp x b := by
  have sizes : ((List.range 13).all fun i =>
      decide ((co pp i).length ≤ 57) && decide ((co qq i).length ≤ 4*(i+1))) = true := by
    decide +kernel
  simp only [List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq] at sizes
  have chk := allChecks
  simp only [List.all_eq_true,List.mem_range] at chk
  let u (i : ℕ) := newt x (co qq i)
  have e (k : ℕ) (hk : k < 13) : D*val x (co pp k) = conv u (fg x) k :=
    interp pp qq k hk (sizes k hk).1 (fun i hi => (sizes i (by omega)).2)
      (fun z hz => chk z hz k hk) x
  rw [value_eq, mul_sum]
  convert convolution 13 b u (fg x) hd using 1
  apply sum_congr rfl
  intro i hi
  rw [← e i (mem_range.mp hi)]
  ring

def cost (v : List ℤ) : ℕ := v.foldr (fun z s => z.natAbs+34407*1000^4*s) 0
def total (p : List (List ℤ)) : ℕ :=
  ((List.range 13).map (fun i => 1000^(4*i)*cost (co p i))).sum

lemma scaled (a x : ℕ) (ha : 1000 ≤ a) (hx : x ≤ 34407*a^4)
    (v : List ℤ) (n : ℕ) (hv : 4*(v.length-1) ≤ n) :
    1000^n*(val x v).natAbs ≤ a^n*cost v := by
  induction v generalizing n with
  | nil => simp [val,cost]
  | cons z u ih =>
    have t : 1000^n*z.natAbs ≤ a^n*z.natAbs := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ha _)
    cases u with
    | nil => simpa [val,cost] using t
    | cons w u =>
      simp only [List.length_cons] at hv
      have p := ih (n-4) (by simp only [List.length_cons]; omega)
      have e : 1000^n*x*(val x (w::u)).natAbs ≤ a^n*(34407*1000^4*cost (w::u)) := by
        calc
          _ ≤ 1000^n*(34407*a^4)*(val x (w::u)).natAbs := by gcongr
          _ = (34407*1000^4*a^4)*(1000^(n-4)*(val x (w::u)).natAbs) := by
            rw [show 1000^n = 1000^4*1000^(n-4) by rw [← pow_add, Nat.add_sub_of_le (by omega)]]
            ring
          _ ≤ (34407*1000^4*a^4)*(a^(n-4)*cost (w::u)) := Nat.mul_le_mul_left _ p
          _ = _ := by
            rw [show a^n = a^4*a^(n-4) by rw [← pow_add, Nat.add_sub_of_le (by omega)]]
            ring
      change 1000^n*(z+(x:ℤ)*val x (w::u)).natAbs ≤ a^n*(z.natAbs+34407*1000^4*cost (w::u))
      apply (Nat.mul_le_mul_left _ (Int.natAbs_add_le _ _)).trans
      rw [Int.natAbs_mul,Int.natAbs_natCast,mul_add,mul_add,← mul_assoc]
      exact Nat.add_le_add t e

lemma upper (a x : ℕ) (ha : 1000 ≤ a) (hx : x ≤ 34407*a^4)
    (p : List (List ℤ)) (hs : ∀ i < 13, 4*((co p i).length-1)+4*i ≤ 52)
    (hcost : 1819125*total p < 1000^52) :
    1819125*(value p x ((a:ℤ)^4)).natAbs < a^52 := by
  have e (i : ℕ) (hi : i ∈ range 13) :
      1000^52*((((a:ℤ)^4)^i*val x (co p i))).natAbs ≤ a^52*(1000^(4*i)*cost (co p i)) := by
    have u := hs i (mem_range.mp hi)
    have p' := scaled a x ha hx (co p i) (52-4*i) (by omega)
    rw [Int.natAbs_mul, Int.natAbs_pow,Int.natAbs_pow,Int.natAbs_natCast, ← pow_mul,
      show (1000:ℕ)^52 = 1000^(4*i)*1000^(52-4*i) by rw [← pow_add, Nat.add_sub_of_le (by omega)],
      show a^52 = a^(4*i)*a^(52-4*i) by rw [← pow_add, Nat.add_sub_of_le (by omega)]]
    linarith only [Nat.mul_le_mul_left (a^(4*i)*1000^(4*i)) p']
  have h := sum_le_sum e
  rw [← mul_sum,← mul_sum] at h
  have v : 1000^52*(value p x ((a:ℤ)^4)).natAbs ≤ a^52*total p := by
    rw [value_eq, total, sum_list]
    exact (Nat.mul_le_mul_left _ (Int.natAbs_sum_le _ _)).trans h
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (1000^52))
  linarith only [v,Nat.mul_lt_mul_of_pos_left hcost (by positivity : 0 < a^52)]

lemma parity (p : List (List ℤ)) (x a : ℤ) (ho : Odd a)
    (z : value p 0 1 % 2 = 1) (o : value p 1 1 % 2 = 1) :
    value p x (a^4) ≠ 0 := by
  have ex : x ≡ x%2 [ZMOD 2] := by simp [Int.ModEq]
  have ea : a^4 ≡ 1 [ZMOD 2] := by
    obtain ⟨t,ht⟩ := ho.pow (n:=4)
    change (a^4)%2 = 1%2
    omega
  have ev (u : List ℤ) : val x u ≡ val (x%2) u [ZMOD 2] := by
    induction u with
    | nil => rfl
    | cons b u ih =>
      change b+x*val x u ≡ b+x%2*val (x%2) u [ZMOD 2]
      exact (Int.ModEq.refl b).add (ex.mul ih)
  have eq (s : Finset ℕ) : (∑ i ∈ s, (a^4)^i*val x (co p i)) ≡
      (∑ i ∈ s, (1:ℤ)^i*val (x%2) (co p i)) [ZMOD 2] := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi,sum_insert hi]
      exact ((ea.pow i).mul (ev _)).add ih
  have e : value p x (a^4) % 2 = value p (x%2) 1 % 2 := by
    rw [value_eq,value_eq]; exact eq _
  intro h
  rw [h] at e
  rcases show x%2=0 ∨ x%2=1 by omega with h|h <;> rw [h] at e <;> omega


def row (a k : ℕ) := ∑ i ∈ range (k+1), (k.choose i*a^i)^4

lemma row_test (a r : ℕ) (ha : 0 < a) (hj : 13 ≤ r)
    (test : row a r ≡ row a (r+1) [MOD a^(4*(r+1))]) :
    ((a:ℤ)^4)^13 ∣ ∑ i ∈ range 13, ((a:ℤ)^4)^i*fg r i := by
  let j : ℕ := 13
  let l : ℕ := 4
  have hl : 0 < l := by decide
  change j ≤ r at hj
  change row a r ≡ row a (r+1) [MOD a^(l*(r+1))] at test
  let q := (a:ℤ)^l
  let f (i : ℕ) := q^i*fg r i
  have eq : (∑ i ∈ range (r+1+1), (((r+1).choose i:ℤ)*(a:ℤ)^i)^l) -
      (∑ i ∈ range (r+1), ((r.choose i:ℤ)*(a:ℤ)^i)^l) = q*∑ i ∈ range (r+1), f i := by
    have ex : (∑ i ∈ range (r+1), ((r.choose i:ℤ)*(a:ℤ)^i)^l) =
        ∑ i ∈ range (r+1+1), ((r.choose i:ℤ)*(a:ℤ)^i)^l := by
      rw [sum_range_succ _ (r+1)]; simp [zero_pow hl.ne']
    rw [ex,← sum_sub_distrib,sum_range_succ' _ (r+1),mul_sum]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_pow, sub_self, add_zero]
    refine sum_congr rfl fun i _ => ?_
    dsimp [f,fg,q,l]
    rw [pow_succ (a:ℤ) i]
    ring
  have hd := Nat.modEq_iff_dvd.mp test
  unfold row at hd
  change ((a^(l*(r+1)):ℕ):ℤ) ∣ ((∑ i ∈ range (r+1+1), ((r+1).choose i*a^i)^l:ℕ):ℤ) - ((∑ i ∈ range (r+1), (r.choose i*a^i)^l:ℕ):ℤ) at hd
  push_cast at hd
  rw [eq,pow_mul] at hd
  have hd' : q^(j+1) ∣ q*∑ i ∈ range (r+1), f i := (pow_dvd_pow q (by omega : j+1 ≤ r+1)).trans hd
  rw [pow_succ',mul_dvd_mul_iff_left (by dsimp [q]; positivity : q ≠ 0)] at hd'
  have endd : q^j ∣ ∑ i ∈ range (r+1-j), f (j+i) := by
    exact dvd_sum fun i _ => dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  rw [show r+1=j+(r+1-j) by omega,sum_range_add] at hd'
  exact (dvd_add_left endd).mp hd'

set_option maxRecDepth 8192 in
theorem power4 (a r : ℕ) (ha : 1000 ≤ a) (ho : Odd a) (hr : a ≤ r)
    (hu : r+1 < 128*(a+1)^4*4^4) :
    ¬ row a r ≡ row a (r+1) [MOD a^(4*(r+1))] := by
  intro test
  have h := integral r ((a:ℤ)^4) (row_test a r (by omega) (by omega) test)
  have dv := Int.natAbs_dvd_natAbs.mpr h
  rw [← pow_mul,Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_mul,
    show D.natAbs = 1819125 by decide] at dv
  have hv : r ≤ 34407*a^4 := by
    have t := Nat.pow_le_pow_left (by omega : 100*(a+1) ≤ 101*a) 4
    linarith only [hu,t,show 0 ≤ a^4 by positivity]
  have hs : ((List.range 13).all fun i => decide (4*((co pp i).length-1)+4*i ≤ 52)) = true := by
    decide +kernel
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at hs
  have up := upper a r ha hv pp hs (by decide +kernel)
  have z := Nat.eq_zero_of_dvd_of_lt dv up
  have oh : Odd (a:ℤ) := by
    obtain ⟨u,hu⟩ := ho
    exact ⟨u,by exact_mod_cast hu⟩
  have ne := parity pp r a oh (by decide +kernel) (by decide +kernel)
  exact ne (Int.natAbs_eq_zero.mp (by omega))

end Power4

namespace Power5
open Finset Polynomial

def D : ℤ := 1331
def val (x : ℤ) (u : List ℤ) := u.foldr (fun a s => a+x*s) 0
def co (p : List (List ℤ)) (i : ℕ) := (p[i]?).getD []
def fg (r i : ℕ) := ((r+1).choose (i+1):ℤ)^5 - (r.choose (i+1):ℤ)^5
def diff (r i : ℕ) :=
  let b (x : ℕ) := x.descFactorial (i+1)/(i+1).factorial
  (b (r+1):ℤ)^5 - (b r:ℤ)^5

def newt (x : ℕ) (u : List ℤ) : ℤ :=
  ((List.range u.length).map fun i =>
    (u[i]?).getD 0 * ((x.descFactorial i / i.factorial:ℕ):ℤ)).sum

lemma sum_list {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append,List.sum_append,ih,sum_range_succ]; simp


def folded (x : ℕ) : List ℤ → ℕ → ℕ → ℤ
  | [], _, _ => 0
  | z::u, i, b => z*b+folded x u (i+1) (b*(x-i)/(i+1))

lemma folded_eq (x : ℕ) (u : List ℤ) (k : ℕ) :
    folded x u k (x.choose k) =
      ∑ i ∈ range u.length, (u[i]?).getD 0 * (x.choose (k+i):ℤ) := by
  induction u generalizing k with
  | nil => simp [folded]
  | cons z u ih =>
    have h : x.choose k*(x-k)/(k+1) = x.choose (k+1) := by
      rw [← Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (by omega)]
    rw [folded,h,ih,List.length_cons,sum_range_succ']
    simp only [List.getElem?_cons_zero, Option.getD_some,Nat.add_zero, List.getElem?_cons_succ]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [show k+1+i=k+(i+1) by omega]

def fast (x : ℕ) (u : List ℤ) := folded x u 0 1
lemma fast_eq (x : ℕ) (u : List ℤ) : fast x u = newt x u := by
  have t := folded_eq x u 0
  rw [Nat.choose_zero_right] at t
  rw [fast,t,newt,sum_list]
  refine sum_congr rfl fun i _ => ?_
  rw [zero_add,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.mul_div_cancel_left _ (Nat.factorial_pos i)]

def check (p q : List (List ℤ)) (x k : ℕ) :=
  D * val x (co p k) ==
    ((List.range (k+1)).map (fun i => fast x (co q i)*diff x (k-i))).sum

lemma diff_eq (x i : ℕ) : diff x i = fg x i := by
  have e (x k : ℕ) : x.descFactorial k/k.factorial = x.choose k := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]
  simp only [diff,fg,e]

noncomputable def rep (u : List ℤ) : ℤ[X] :=
  u.foldr (fun a s => C a+X*s) 0

lemma eval_rep (x : ℤ) (u : List ℤ) : (rep u).eval (x:ℤ) = val x u := by
  induction u with
  | nil => simp [rep,val]
  | cons a u ih =>
    change eval x (C a+X*rep u) = a+x*val x u
    simp [ih]

lemma deg_rep (u : List ℤ) : (rep u).natDegree ≤ u.length-1 := by
  induction u with
  | nil => simp [rep]
  | cons a u ih =>
    cases u with
    | nil => simp [rep]
    | cons b u =>
      change (C a+X*rep (b::u)).natDegree ≤ (a::b::u).length-1
      apply (natDegree_add_le _ _).trans
      simp only [natDegree_C,List.length_cons]
      apply max_le (by omega)
      apply natDegree_mul_le.trans
      rw [natDegree_X]
      simp only [List.length_cons] at ih
      omega

noncomputable def fall (u : ℤ[X]) : ℕ → ℤ[X]
  | 0 => 1
  | k+1 => (u-C (k:ℤ))*fall u k

lemma eval_fall (x n k : ℕ) (u : ℤ[X]) (hu : u.eval (x:ℤ) = n) :
    (fall u k).eval (x:ℤ) = (n.descFactorial k:ℤ) := by
  induction k with
  | zero => simp [fall]
  | succ k ih =>
    rw [fall,eval_mul,eval_sub,hu,eval_C,ih,Nat.descFactorial_succ,Nat.cast_mul]
    by_cases t : k ≤ n
    · rw [Nat.cast_sub t]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
      simp

lemma deg_fall (u : ℤ[X]) (hu : u.natDegree ≤ 1) (k : ℕ) : (fall u k).natDegree ≤ k := by
  induction k with
  | zero => simp [fall]
  | succ k ih =>
    rw [fall]
    apply natDegree_mul_le.trans
    have p := natDegree_sub_le u (C (k:ℤ))
    rw [natDegree_C] at p
    omega

noncomputable def facP (i : ℕ) (u : ℤ[X]) :=
  C (((17).factorial/(i+1).factorial:ℕ) : ℤ)*fall u (i+1)
noncomputable def dg (i : ℕ) : ℤ[X] := (facP i (X+1))^5 - (facP i X)^5

lemma eval_facP (x n i : ℕ) (u : ℤ[X]) (hu : u.eval (x:ℤ) = n) (hi : i < 17) :
    (facP i u).eval (x:ℤ) = ((17).factorial:ℤ)*n.choose (i+1) := by
  rw [facP,eval_mul,eval_C,eval_fall x n _ u hu,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, ← mul_assoc, ← Nat.cast_mul,Nat.div_mul_cancel (Nat.factorial_dvd_factorial hi)]

lemma eval_dg (x i : ℕ) (hi : i < 17) :
    (dg i).eval (x:ℤ) = ((17).factorial:ℤ)^5*fg x i := by
  have xp : (X+1:ℤ[X]).eval (x:ℤ) = ((x+1:ℕ):ℤ) := by simp
  rw [dg,eval_sub,eval_pow,eval_pow,eval_facP _ _ _ _ xp hi,
    eval_facP x x i X eval_X hi,fg,mul_pow,mul_pow,mul_sub]

lemma deg_dg (i : ℕ) : (dg i).natDegree ≤ 5*(i+1) := by
  have est (u : ℤ[X]) (hu : u.natDegree ≤ 1) : ((facP i u)^5).natDegree ≤ 5*(i+1) := by
    apply natDegree_pow_le.trans
    exact Nat.mul_le_mul_left _ ((natDegree_C_mul_le _ _).trans (deg_fall u hu (i+1)))
  exact (natDegree_sub_le _ _).trans (max_le (est (X+1) (by apply (natDegree_add_le _ _).trans; simp)) (est X (by simp)))


noncomputable def newpoly (u : List ℤ) : ℤ[X] :=
  ∑ i ∈ range u.length, C ((u[i]?).getD 0) *
    (C (((94).factorial/i.factorial:ℕ):ℤ)*fall X i)

lemma degree_new (u : List ℤ) : (newpoly u).natDegree ≤ u.length-1 := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have := mem_range.mp hi
  exact (natDegree_C_mul_le _ _).trans ((natDegree_C_mul_le _ _).trans
    ((deg_fall _ (by simp) _).trans (by omega)))

lemma eval_new (u : List ℤ) (hu : u.length ≤ 94) (x : ℕ) :
    (newpoly u).eval (x:ℤ) = ((94).factorial:ℤ)*newt x u := by
  rw [newpoly,eval_finsetSum,newt,sum_list,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ 94 := (mem_range.mp hi).le.trans hu
  rw [eval_mul,eval_C,eval_mul,eval_C,eval_fall x x _ _ eval_X,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.mul_div_cancel_left _ (Nat.factorial_pos i),
    Nat.cast_mul,← mul_assoc _ (i.factorial:ℤ),
    ← Nat.cast_mul,Nat.div_mul_cancel (Nat.factorial_dvd_factorial hi')]
  ring
lemma interp (p q : List (List ℤ)) (k : ℕ) (hk : k < 17)
    (hp : (co p k).length ≤ 94)
    (hq : ∀ i ≤ k, (co q i).length ≤ 5*(i+1)+3)
    (h : ∀ x < 94, check p q x k = true) (r : ℕ) :
    D*val r (co p k) = ∑ i ∈ range (k+1), newt r (co q i)*fg r (k-i) := by
  let m := ((94).factorial:ℤ)* ((17).factorial:ℤ)^5
  let f := C (m*D)*rep (co p k)
  let g := ∑ i ∈ range (k+1), newpoly (co q i)*dg (k-i)
  have fdeg : f.natDegree ≤ 93 :=
    (natDegree_C_mul_le _ _).trans ((deg_rep _).trans (by omega))
  have gdeg : g.natDegree ≤ 93 := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    have ii : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
    exact natDegree_mul_le.trans (le_trans (Nat.add_le_add (degree_new _) (deg_dg _))
      (by have := hq i ii; omega))
  have ef (x : ℕ) : f.eval (x:ℤ) = m*(D*val x (co p k)) := by simp [f,eval_rep,mul_assoc]
  have eg (x : ℕ) : g.eval (x:ℤ) = m*∑ i ∈ range (k+1), newt x (co q i)*fg x (k-i) := by
    rw [mul_sum]
    dsimp [g]
    rw [eval_finsetSum]
    refine sum_congr rfl fun i hi => ?_
    have ii : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
    have hqi := hq i ii
    rw [eval_mul,eval_new _ (by omega),eval_dg _ _ (by omega)]
    dsimp [m]
    ring
  have e : f=g := by
    apply eq_of_degrees_lt_of_eval_index_eq (v:=fun i : ℕ => (i:ℤ)) (range 94)
      (by intro i _ j _ he; exact Int.ofNat_inj.mp he)
    · apply degree_le_natDegree.trans_lt
      rw [card_range]; exact_mod_cast (Nat.lt_succ_of_le fdeg)
    · apply degree_le_natDegree.trans_lt
      rw [card_range]; exact_mod_cast (Nat.lt_succ_of_le gdeg)
    · intro x hx
      rw [ef,eg]
      have ok := h x (mem_range.mp hx)
      congr 1
      simpa only [check, beq_iff_eq, sum_list, fast_eq, diff_eq] using ok
  apply mul_left_cancel₀ (by dsimp [m]; positivity : m ≠ 0)
  rw [← ef,← eg,e]

def conv (u f : ℕ → ℤ) (k : ℕ) := ∑ i ∈ range (k+1), u i*f (k-i)

lemma convolution (n : ℕ) (q : ℤ) (u f : ℕ → ℤ)
    (h : q^n ∣ ∑ i ∈ range n, q^i*f i) :
    q^n ∣ ∑ i ∈ range n, q^i*conv u f i := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    have h' : q^n ∣ ∑ i ∈ range n, q^i*f i := by
      have t := (pow_dvd_pow q (by omega : n ≤ n+1)).trans h
      rw [sum_range_succ] at t
      exact (dvd_add_left (dvd_mul_right _ _)).mp t
    let v := fun i => u (i+1)
    have split (i : ℕ) : conv u f (i+1) = conv v f i+u 0*f (i+1) := by
      simp only [conv,sum_range_succ' _ (i+1),Nat.add_sub_add_right,v,Nat.sub_zero]
    have eq : (∑ i ∈ range (n+1), q^i*conv u f i) =
        q*(∑ i ∈ range n, q^i*conv v f i) + u 0*(∑ i ∈ range (n+1), q^i*f i) := by
      rw [sum_range_succ' _ n, sum_range_succ' (fun i => q^i*f i) n, mul_add,
        mul_sum, mul_sum, ← add_assoc, ← sum_add_distrib]
      congr 1
      · refine sum_congr rfl fun i _ => ?_
        rw [split,pow_succ]; ring
      · simp [conv]
    rw [eq]
    refine dvd_add ?_ (dvd_mul_of_dvd_right h _)
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih v h')

def value (p : List (List ℤ)) (x b : ℤ) :=
  ((List.range 17).map fun i => b^i*val x (co p i)).sum

lemma value_eq (p : List (List ℤ)) (x b : ℤ) :
    value p x b = ∑ i ∈ range 17, b^i*val x (co p i) := sum_list _ _
def pp : List (List ℤ) := [
  [8093758106297645685007688569403200060905405632566788096000000000000000, 75130829062312806839535111017104755628826410822707157401600000000000000, 314213951812901623974728599646227557085524452898025242624000000000000000, 786729189299984217629424129195423146098097705341554130944000000000000000, 1310110178080800511123755153552523861304623878920983805952000000000000000, 1489126410926427832861017797620381281876343168017894211584000000000000000, 1107126393546037154187955394675384048681285866692378624000000000000000000, 457910429044885125607418448673289460730539198186714562560000000000000000, 27920971624678412917860884572670774117346362083143843840000000000000000, -52683411773387646452001599034612223819967221879719198720000000000000000],
  [16929837669002421707148385318649709760723025402359314441830400000000000, 153881811124900917496773344500805387396223702916863928467456000000000000, 637662286476206887609671143591881702556053306144383476190412800000000000, 1613538572049156437075796563925555619289061194079789500301312000000000000, 2777913009788835154164016623860930152748013134469082512713318400000000000, 3337394669696155707984091959737311965182706358724164202004480000000000000, 2706123074374579596801139180609759865040974479501545381101568000000000000, 1335354617682202388604812216336837193472314756118435477192704000000000000, 259874918292295108741625604403809070866343063865010587860992000000000000, -59708806245310949524071864494535307395256288840457264332800000000000000],
  [12330113203009781724365163857140266143779591220107088097558528000000000, 105679903403212700807819358775889116328199954545799523145588736000000000, 414836697215334702453273578349546427179690112069985163542814720000000000, 1015649272353188076179477309304911536974818466389916740363550720000000000, 1742770549671478306466572749055439687674030980994618114474598400000000000, 2143857933263438342854578185915144118674000696874023682866626560000000000, 1832221882778516096777764517764524760709719617125493606988185600000000000, 1013568775903987407978577310607297737117148335821036509809049600000000000, 279870529069529389255157324889128064139359604655839431966105600000000000, 42618208733121912120906675532606031546662502400000000000],
  [3576727492295651509197355854320094392471852981273207172292224000000000, 24705207325210051188688969570928758391291891433669589514816793600000000, 68675223596796724655150712813373108965208901944238524763865984000000000, 100843533567613508496853440198631351358659711358755899233186227200000000, 84220409334844973830708456404604240651292656306945440519899904000000000, 32415990964274990015745272804211342213204950498657997797486592000000000, -7079810929330537765570998715178746048240502318391001426053888000000000, -3574732677823358388459804291181377166849905834681603651669504000000000, -5419802782644071843400938696009681188870556062080000000000, 993129348991732234041420984960000000000],
  [772931940101571866597891206204327713686354625818286312727770048000000, 5356192073142511674524856113333955582324765505352959295314589760000000, 14463374258888606169159270692686119141523399086673753669179052224000000, 20232448429510778738591118950674646207724121951912212100380568896000000, 16241787384948643614394136728568686538944599078953895307936802304000000, 6751920535697456431304279968965727390032535538260167187813681536000000, -566039067979396601733224791870812180646471350314290726444965120000000, -473866855615269309685218871093364471748534694523185920000000, -3464569678944648028062591554790052800000000, -304156749326280056640000000],
  [41240320390733466441731725019573134888031982227396133535484096006400, 349531734678553880191309314537436746668080833272161779402061292832000, 980470017097595262519153447258464990862785798954312375907692985120000, 1360802356406290686826848902707664235753912249128675731919434296672000, 1161687411335951928261920520996137376068755577578203090251440811424000, 652829636508487031200024002276904380573458229752965810410463870368000, 10444514906284578586894560533904432008293883882794416176352000, -622864618270987712808315320584046397366624000, -6565519022713836602301216000, -27151200000],
  [-4641994409229755429823482010761928397858560490046023963323437207776, -18347178647699490917625719889128394203296291074758372173961522407056, -37565444884668245440209528643681646136480223230300373366954497788800, -50363086253926486550338460748912699384584967858954672635092846237680, -34546214141255285372707567579030258550958196658165983047922741405200, -7187807125648087786889726870117202632923628950375019712616142080, -36292692511113919406686869930840235980535116800, -119518719808217774680571267600, -3399254031200],
  [-80241201007383645326607941710159814479225850930968396020794493338, -335121868508768742762297228626662157718649526277468852169104813528, -713295183972878557114220405233136954400102467924526970424640235336, -700663678162097444266713332713866446753885081869624657913260714886, -46178568170477917757318644031392741444816685272920911153118002231, -3848787321200218834036477736568980425947364452490, 116686987534392115014310643526533, -413822506404963],
  [2891576530745566560675966652468051513291304746597446957938835167, -14533846974583032958181312403934866427312840866846528342863186792, -61426310694940823974100138816365151400232058518778775996970465213, -53078167700823286215560857052319304026416151751551350490694605188, -3276103426718316014595412059345514243614421168640, 2360218685498731216173372697722589, -86153713138066484],
  [-1707792645748769777273940647319742227909300786401871870821665855, -5776266375435668663207766133825910039723695517718640473168647183, -5326692216531200294372562467001816963455809069210221154718627571, 45396609003928132990830372952247038267999366988410627, 529019178052516752176371070842910378, -817746616829568146, -22],
  [-17295245249367077668313746060710076747677165173587812283569324, -26065301341605259787347355977910387497897447800960949414044380, 1005202950717983895191444483837545504415948828416800148, -9367835102022194089550911573980878378, 26865619673501841739, -6656],
  [54587869459181011582109053397303137286953366239992444075723, -116670865543941081875329181208916948499499652452987481923, 4850926720010004269193075028642704473406, 45998650059112589322744, 406895],
  [3658966580438044356432761508188790149116919793318518046565, -95307097940262936987435821820051819388703, 2515441469317439563703138, 60729554],
  [6049511238034865749544114103577764174100558, 544363078697226498034005576, 1833538448],
  [14037420544017387362533488231, 443683689528],
  [9074942387062],
  []]

def qq : List (List ℤ) := [
  [10772792039482166406745233485875659281065094896946394955776000000000000000, 226389025681223577396568567833390672719168843063031916108185600000000000000, 709529089657433885049190531082138249060577980488251551514624000000000000000, -352433138480585266627255944092382689919055056373702674087936000000000000000, -2514288745586806520770752907940765562647150259084410744733696000000000000000, -1682918905689094978262739079561652877705032935725750083911680000000000000000],
  [22533613937442223292214500859122763691522346810540247522076262400000000000, 518487007165069833541542963711863100847784158764923250228048691200000000000, 1046209855968299819655014382022310538657282135990545823775339315200000000000, -17410518844037836097698384887043233541592004081895501589883165081600000000000, 30865430674456539637977851904737800503303047801923360316567951769600000000000, 1400466260325218545558784741855471014692224054708702500968352972800000000000000, 7291851370482426422032088421689538612173320364944002666988044288000000000000000, 17112220784650325184216994024634935186080059428320923788923371520000000000000000, 20863699806527621925955566338754257316739370637525886126962769920000000000000000, 12872368079362417541553065137230052454947847414956271427130490880000000000000000, 3180716731752389508916576860371523938862512248521667658593075200000000000000000],
  [16411380673206019475130033093853694237370635913962534257850400768000000000, 333697815719710231643494633284955888697262053249896553683660701696000000000, -422635819782806508209477127069732128412745522209470306891259494400000000000, 129822368999637543815180909874699319478266507463522534327141601607680000000000, 786190665638844828083554393005230414022890052374381823726483618201600000000000, -196398062049809647375527697631189061338710524196598487855993586394726400000000000, -4428962384443772520554660630369952698085553137105544725407533431717888000000000000, -41830019724124284142953988560491844140932814012624570706484124593815552000000000000, -220133771236861020474132757317911671336635479927232341362922250425597952000000000000, -719752133162074132384468821677045518944394199460644855709259899112783872000000000000, -1538388714372441400926053457317535715634342544058195196596392404385792000000000000000, -2190533006514789557064186158834115422973351619938501022908660856258560000000000000000, -2062858126605066912534118441166825189304451374844991073960460851609600000000000000000, -1235123945153616927367282455419345417751133811415512820212396379340800000000000000000, -426188948545439293407585745156615508118835486464125655561975811276800000000000000000, -64562364927595099606961394699424546884583432648951061337881051136000000000000000000],
  [4760624292245512158741680642100045636380036318074638746320950144000000000, -3011418618309593389751655611873576319904356335004476996246387635200000000, -291804603419224224517756132403164272833969246611649566582732974028800000000, -1232251420584904379608990563423870494357381505631957412922914410236364800000000, -50891287584488747244074822322460577577987150994270000713403969137810432000000000, 26441841390925834873810519928078110507754320917010673020146557979491066880000000000, 1814965876912081939378094013680447539219525783139240736333476082668909690880000000000, 46955914562657232546901701851090169508449971339746439155668998675517656678400000000000, 646557517345833980529982920992795956035043467730794528865749738374794346496000000000000, 5473168403005546686881637273416586852148281655374781937915233203330968464588800000000000, 30861024747716677310660375330481718116381994608478059166827145809745009606656000000000000, 121763853130391046711139337557683776593395045388137746105609754809087087738880000000000000, 346711567940848824021302644478001640789279786076476227936639693884768267796480000000000000, 725479733382585305385645436313520702872395254456540647098724481030627693035520000000000000, 1124345143430911849409253630685753531802872072162689810168458775727695609200640000000000000, 1288181634585233493734378840761008378648203724514914001199938437717910978560000000000000000, 1077035395338326406828561405333074261792019468371198602948446813918147379200000000000000000, 638833625586445344852982980500912619095278250555648467227242664403009536000000000000000000, 254682444728858481901476140595521954777706118189716585806584395384225792000000000000000000, 61206683850517677648208626641129143937911334915196046320848599852646400000000000000000000, 6701732674356795546297514044472129561392900377699158676338365691330560000000000000000000],
  [1028772412275192154441793195457960186916538006964139082240661933888000000, 1630583253151266014447041231575202709770271321424217060576907208000000000, 334828396959917108028079052427932993732337483483293345782095954864000000000, 11723242497541478708780941606024724994995017960479618752118915307075466880000000, 2342031193042325305048988747527621114837462025087556707799424885342132025856000000, -3595487336572244412713449584397406510477227819429858694253207177962897964218880000000, -674296693539753695905988099944238555304380786493476655539767714734190642726502400000000, -42333221370818685047902705325103972102690046640818938157590953815144947466251571200000000, -1315972832043456436966858027117954142251714537659125581555972370424452160118505472000000000, -24065834596958461997557492345910319998296518607913524633482862966525484971463856537600000000, -286116274280606499895255546990994243865594776219413558517695970372995468562763417600000000000, -2359174318280982436293069977246336218222140952991436381826734464958720954022642851840000000000, -14101940511718082553675442150592020925900056557773653906669440480630241332398242037760000000000, -63040721892105989565531458383005430162759346295606146489616426952698567014034712657920000000000, -215442133220980246326785781102585298504301307798159429310084372931470529770719849676800000000000, -571432832509154742137568773540407253506368742540015556257616578830120656039412105216000000000000, -1187583735479268572701772079009449603403766127700739270141042535917160959373014204416000000000000, -1942817150266070517535419404949278058886780028213803536995879022360536046214214320128000000000000, -2501446041479397463356550059039060618801570645154878306286206649910099249233684070400000000000000, -2521160799124522353370257159120305784156178221983003929708466612863742379796793917440000000000000, -1965861288842513302955286506379173619837161238180353193485372894985833761601617920000000000000000, -1161815801014338013345419144177347751390397358955576108098599560241812533906138726400000000000000, -502945678057260593939479597783404237085802641403410003753137299064737473908178944000000000000000, -150389905418709380998942252540372300980524630909262036250484349515631601593090048000000000000000, -27754046846060317194532464011881386413484942316016469798738042018245176964677632000000000000000, -2381804644009796209188410973769042603818002586896426911518271601057958828441600000000000000000],
  [54890866440066243833944926001051842535970568344664253735729331784518400, 54532284320805791113406485451283866700291787302543711945505008498336000, -387369314013973952087984571383243543668014449267208911766120444500734656000, -111468022707451297799140087069128412969838223936446185565398553694726915422400000, -101788946724330289100850350102581660379916284702821578072464941270139112266393856000, 491152427551688002365878234959788809178675162410617531254237834826769393422345186560000, 242480818908319728437632669242671245861003504266301184612728572481423500604202230333440000, 35179116100775899459832172612504731459727794818282457480783541345353800271358769228408320000, 2318839510490678025234523419024145952574159601798846794121806737018159096408075612839034880000, 84823137705651758807986793212537278315473287772308583200723325779871449463447906232873676800000, 1938777330548007485216705879087618235741839814710333898726806789136489317442374988386214912000000, 29939045472547375807931087170392017907865990117172972102795683757480505666046554559197984768000000, 329875837827275908620733742074815812801308079703643983291808860539499358965951014302524162048000000, 2698135202421410491086726898211189938654077692620308509026490042542673735349117561439327703040000000, 16871589702713313974165826442751729853185565467726162487278148142095665560235193095004712304640000000, 82460413872652393885028923646542953420704662507754542264756861918088559465415661704971080294400000000, 320320221978833642751073780069850644735239425672350602620448957943604543622751073208869113036800000000, 1001318602834252548210227835094034639178249994091934219843008992666746027107457675532893487104000000000, 2541491358837936235668465321360321995616293531051979987130543380171105917024516919934591303680000000000, 5268628182569311890578030178023148123164233859748151308130575438791577080459543607428879155200000000000, 8948603924734790058074503179386103406132121028891302502274895992520623382247306849613766983680000000000, 12457506518378398655070127284867728676124857373914048063302424281680261078289484317117959372800000000000, 14178750121092156400193000598551684833182978124750354103483700999433292494267327097551454208000000000000, 13117479869730652979239814504280344798812007122245949813619069696181817556121105591187066060800000000000, 9766959512724056360974743929129558233096412481683081425016763753510772077545971592808785510400000000000, 5763090632826757681800733543532115289007233637668293577961420761502209816295371952357376000000000000000, 2632135779977499910817659863423236858924550363240735368374314114264050363708523812487168000000000000000, 896989654213676512289915456344073396338488181172982785678076228659892217178177596293120000000000000000, 214627593277267584313012818257120337158272430756227677365532265845134372439162271825920000000000000000, 32160183651491630613242879466703158326882161673043713848688025064795644712995489054720000000000000000, 2270297923912240568337389430008556084152129836344977511649133295292594482267134361600000000000000000],
  [-6178494558684804477095054556324126697549744012251257895183494923549856, -3597156829650984960040174518208727988316591251034407974926912722838336, 442492288233046828609452536305503343271673163027944160185474681187572741280, 1059799812070838377379575582250068045678324410762870521165573064887108672952602880, 4370930799986023711325705199736033970570854890244658091044802593685777000275286927360, -67196184551459769341727366863919749991910514116217820350764351503920544558866099433792000, -86160627666503048351148920283738804569229345042130133154403157274201503028731669055644928000, -28266079796471062896777966707096031763135108329130379042097038347772462158581514840009659936000, -3832416578112166714466326201215831708904041888877361868316931484411085922413077089907365641728000, -269749247547182317657632304756403857053680900937494424478626347568046550117700958836622146389760000, -11308703274567357196735459108789436078619665197634794147347388191826134193580652998010713865638400000, -309397534176850618106263310521153973491647015799152914780301026502806058194431268712868290845568000000, -5891500122363813894514664464165295320916370013255628384958224829160402241749128853350698407713177600000, -81849169896141828672255614740629913485117641360406101379225841010324504130846341904914725841195059200000, -859619585714135322378196081108159842625404631371157686432610882057398135893748553490532406465824768000000, -7013924032147620830453988500663400887506010083648456452285060415436866677205456491012003199870003200000000, -45417721762779608527303144932290530124968949272023933910813066496564861787926018176917393844535255040000000, -237338151074289977412636047121412920822031911810800654874182765198624956954706478538977562217078292480000000, -1014169103141364568540403158249099411100309148648765884950885709666191528949758269489174999356399616000000000, -3580394203996526869397859052153789248238394950237530922790321427139681253594215687689973313333564620800000000, -10526136497050065811640313997782930728917426151607261988697296457712560488829553208121945304837206016000000000, -25922112426133381533672241014002383657398328622253858233142964091237959877298669531292373365984395264000000000, -53688074392970937890405480825575840422045312490999449351876328651597291519455215397521262959813591040000000000, -93730472087516910811778439408830607940850823379073881507865216163738597431662887127922824901390499840000000000, -138014890689476239995726136126587034856716889641838932095917826952280741997634639660683800336007168000000000000, -171193314172193395392867281682263128801663347222652495561418297767939096171067164611508753858166784000000000000, -178314026995288006309916244450808014168962830376297876272847812286954185830588011116770642671960064000000000000, -155113816138310480810178711883250129786559616860130335018696400088313687485299647804897995243126784000000000000, -111758374374447624455034704112120639559952671119611561573959515852120483659613876610818437074649088000000000000, -65895502440376989123966452965271701769181350962256421891800811995802724107366215287816149078638592000000000000, -31253156011149175721625027429271954776443861994641971851727323625733033676289533963066613825536000000000000000, -11627873953375410023590955264919556578810800232089191057280152216181123335857233288015702261760000000000000000, -3267171377316442235706557822594737878940538429358140084080987815749691258751076171055523430400000000000000000, -651634904281050517787951837166962644991464156508352789747620781955862418512551434405701222400000000000000000, -82201506478822630374873897975697658767117282122340220224367788718623549029848970418559385600000000000000000, -4929631352040990082961858095408734020938332482608378606825375008398804949697946786463744000000000000000000],
  [-106801038540827631929715170416222713071849607589118935103677470632878, 341619110252867355706913442928603624758294228242330352168866950174171, -505653208734785435338872961852032269210908879316858637365916137523686866642, -10076132583547465323741291245026935622021630080814627326348790165121384116585461240, -187196414908198913392443071685066189246095458507923026351139546589816722627324510400584, 9197836832392254541845436548935301907674988806304571466182407976985222933895916399593092720, 30476522557256611025524986364478682766103466488910197176108890819851540602726156395633300798720, 22382971339405186359121011420889353033976913003600815749503452125849279444212271394633135731628080, 6145683569826786362660662487352531065014435868822653700370573206316401619002890666026014679689692800, 814955395701524413376351074352352083463952703247209304842730517289517495539956254648928416553058352000, 61031389542352488978160254430491775786632094908966645810289434003709459926870962864169904581827054112000, 2866368388714477885396073217921510560165743135710850095768745286339838744300231024802562940881497475232000, 90921868121131159275457147696268124587569678888002712768684476370856046616861865426460742923902852997120000, 2057036240607182615155352372606272216704749885337255216911112545693647250000960692515340792535681068362240000, 34592384408919145560940133390453179382376161133130905770886499996103853613973855237431906634992643649934080000, 446442660043056577965445428603030979881654495253917326162540432780281142450462667809482377035049412949030400000, 4534567988673931464738279300526347086913915163430074538325616637562246237437274696873442043150708385358848000000, 36985023305331708964873785000893493539203327595118355644733773727475734693344873074708542294992597012675072000000, 246193915228660552533843875968299973996549074532999265487122967966663466764872518623653740300825893359499264000000, 1355188696594432128012042957644286557628465696583567681908357130232458642010899596511081603889930588688648192000000, 6234912670490982392056777875872502033847588967497847373207048497270883656439304083218606190200890870966118400000000, 24183695129856681771033585663637777359382025129146914629203884126974538968912981240315548063372506649525862400000000, 79631442823744580368084533207120135987805833530696123254830491278401134518865030346875172284979742137098035200000000, 223809563068340614440436732625098810504093566286464453948517850124865129692280140470623481383159954943807692800000000, 539128801735483486922978360448328524393966074092051123953618199369507397500941542372235196342630495547105280000000000, 1116312772041862195711816884017897749003698766017234873223918482080589832395359008665642120324922369444823040000000000, 1990288522254283658938270702044595659690010431331120390264791713871800676354244147238479946610964771324231680000000000, 3057341716708360804361386366187085428132299949022587431858167875469475654337711003613812069792259832332288000000000000, 4044081601666284083480770846074682869463393747364432306181264419628980560657034481861097324885215649932902400000000000, 4597748248390750789828825812845398729627535859277035906597186100923333158809984758279533252632523333664768000000000000, 4478215507578965619365618879020102366844600319586687895331046106579233406593602570110640621849803957403648000000000000, 3718442923283409065538819341884106136246091571028749627681190252532151314149654534610542476328965189468160000000000000, 2613888364729854908069748191347685463204234700413485994401024577603823493367653626983972444034872996003840000000000000, 1540683969380429239723838224829224396529280988036588407112522613175317494178150064176920759052220094218240000000000000, 751497812268941076030730304289565582487148998948460652038551512899206604660292552061904522301538555658240000000000000, 297860422591482416797902439642495102316830423241596699229746490476215488594405607161074264231335690240000000000000000, 93474628138760534604753049542916655555128231912791042356034759219301929251725215360204255911686963200000000000000000, 22342445575813236237844334495421753748419636408324924708610018732529031941759406127758894579843072000000000000000000, 3820503378221374661098876664140608034152545617806209663774333712767144697691388835917609622306816000000000000000000, 416178313738933748494217926983285925136054343990205926446733424124424137845306598673131365072896000000000000000000, 21696294892255133986375683822468049398197529728438353907188018261937052911107957662233756958720000000000000000000],
  [3848688362422349092259711614434976564190726617721201901016589607277, -16839636569440072530169722394140709676619730013747580766420675847341, 577845798425583785464951955665212318299865332198988171089408387237141416228, 95799554069993584809876009616190200780600258460907730947417541071921440279252002896, 8012468666066021587201230541929513639495751561199936867043122835324850958699895787729656, -1259196602182941361187363695178445530069894630519437515232184852420562670572887738539734492450, -10761216332075702118192769997226109370042093125049763364280820675196562868913656047259158734050060, -17610510612701107491328909792863806233427050582544086514932248161357058993930083402573069779793134920, -9711956628332435408937569546548625464300406330491326612741491117409276120862500996848375430314769006240, -2397566507170637644017940156936772757030681056015865398220751291960218780795083451728721975877510698488520, -315783760826605920549085199454962546094344231812118378181841934516196463498926651527187310021400763668240400, -24976720799756108042385745180414650431005146543896993605112907229723432014323561084985011653106217976044446400, -1290299203908644695217842008066657799744657540950991670535641557228430975410170728979270392865094647344172091200, -46318282958531407997882526612364498576558500950274330552601386843630531387511752065055295504226992165768195824000, -1210966930608210034648821230779511672405145202700934004056571418569280107422932704830509527034951626914938986848000, -23915466865717950462153612343338883801825364609179464254771019254975991883683277057772670920247614248166274318960000, -367223609240721800081052964399818710303873629713811253726566529508837937957181287198175826615164642131676253803520000, -4487023479373938449478196438883579886838053987037578832215326832808795279628660664325043095921089397338867215712000000, -44458027872193238011153054941193174550541133100931219594480513482016086088751720507024618325468774448634710708288000000, -362766440866356622441362383294780852501214363441709936904524680073200338918128303411700727637633638560212579723123200000, -2469132538520019434606614514878649324094469688741776346000422652796815075717082995559388834480325900633464818713472000000, -14168184475118877163671049629939025769763166930036663232280285854593234313980560430062861454523624361306223065749760000000, -69146727793192263726232676901653014969747867166695490276479606198562287508886605416010255921788509002014166594787840000000, -289134705921214543848945391966120529279348838795627007034967439934839911064398844187935359530119829968368038854218240000000, -1042142004709291909350138014445242662434087182720614338940564264877803609349818679825948077368389319044172776800727040000000, -3253821692270500778966443433202445314841070313676802895949668594773480992006399211390915414253567004796534382934272000000000, -8835101784035756004182195872884003319169981889075881919837283019596483190507674307733880838356744273864446296701440000000000, -20926590553348529952661725494459250253124353625552645983188359319523780379945689557370186562568207857158981551694848000000000, -43331733915792468981693310425618234302142370853882045379765579659295236308874547045731106150276251951811957647609856000000000, -78547787577391465189232791235262888512911921740764416447672496855055469349180221749031239049272767318495400002476032000000000, -124719281291190910357904423220033935659615283367060656708467623667849132684090210627836148736006356424672155875225600000000000, -173420627361229073115358221669447814465001874489239240244803743418767311487228802632367774314402174049563983395020800000000000, -210938266285810362685956866362157974227414515794461832787468175215142077139736209614236262815231564720725412498636800000000000, -223978541044790795416596208419546743679974833654732751512517363159963561033843389762837756782583239986847436406784000000000000, -206965191563727352286659798175708989194679951443259279046393794943053813329358573779340537685508159972379408662528000000000000, -165701066890562871218901284923262315999562086915228181658625134792432660067717473731765476938854596609211550924800000000000000, -114267685598650584723484188054310600331087287902308620437933420685809412660606602429618819380937727689542963036160000000000000, -67342106002882277341262942613152097187607383862046706357409166914428531889461691576856497296274909683182199111680000000000000, -33566842234651120454656578010015891704834658623980680982386165922434352465949880318336111935480965707002150912000000000000000, -13956720018975169908467133308015883343678605522426391612951523970074034211925105657597160698382949370504950579200000000000000, -4750311506959751662419393655855394188190912701189278983393221959759143685143798039191124128154373743485648896000000000000000, -1288880796350674497103099487075522152307877829309182393251786007463852587287767380761621552978175740331687936000000000000000, -268040725539412118286012850121857968561902214574839219457731594058506360584636110561428463742367184642375680000000000000000, -40113398188295494941532018703657134212718216784859366046028696400144262838769246332374002043663222025748480000000000000000, -3845206895348607371060455251512285538652300120561064587619558864059934708478553507157674293726801611980800000000000000000, -177300945668861830451467021123422173482690726305928391920950995037578481521667945551015121762677843558400000000000000000],
  [-2273072011491612573551615001582576905347279346700891460063637253005, 2142099053739310353177524896941814689806542057930446585366083037377, -660346084540514528084306925919652898378276890025578245998207350731708168898, -910821033210152834765211998801955294642496574009374541725858654466309580603596473009, -342908768290015158313402789766782093505596690145781103882102407408628737098082088148680916, 172394048946772453345934189755880870601406106034145243666933447280657131609029090116758064526500, 3797195400970501980962584288621206023726369622006438729564094275466894827451851231835099606302102120, 13815818106830633725679207951107444174857864233090516883375157218690738609789520265559354210454279355970, 15237222000208888042026107950461506462004004249339440752930852727065761727100006829498527091443289436156400, 6955043414579046990322499023794146342732318118647349680720782089749714501119503601015787157513539062492182720, 1595969461948743326999386851715432379880669333269892619829160497000232594013749862783589651128466655285622843200, 210054664816916407245101904619976344292819820563223516816835552855663691778733238957345434649393040286227427215000, 17418917562490372506720839753231135292638694186252767100792270374039248003646989807347206078294107771842186820159200, 975514601953763421003350136814738276241771352428588917373746972352230932590387743694653040787449062811369477288733600, 38893584395574203587811057092829854550665286527160379579159988558976260001103477500681986962374806769578856137824758400, 1150182394501176599904858542742430952639577719150712241213012767357285171911334762916503865557745682423931441291628128000, 26062527095987649952851240711080087567448416148960416102444212942194745395497540278190865218868175669676832335619239808000, 464508000206513791426065323138482981268766067102439275480052365674542667676823977554659014395304831867679763787954827696000, 6652271340045004090261453106016299757997251239071306076820119708803366727856588148233349464588144990038647247149662439200000, 77910605973375420868191040186282744088228059926106529202391167189629774940909571013411511813444953010469077995169780099264000, 757252820172548278700380185572228508375070416908740700921673721580952806598518729553639244426708152716117357723184237323520000, 6183605364572175281236834531555973154581926768519314130115880095173585212789968153549579750463849151317452678897412664539840000, 42864664217616508802509779195777825126237048471534542277533393414814831980436550677983817359774630003863803359026298402231040000, 254460619137345434416699808842008768689218795214740353256549099618114215864204364652792014947868749204030797020698329337563520000, 1303257030294386870357756764749845049768940638221459258923786683781696124616951034754132696951803400739631367694558100888983552000, 5795055280056497874662924947986393698537993478269219271429407860335975755025397893297048004043689367308199533731543498212736000000, 22490810368053165096959303265825732494673486500357452890995492661711388182959562291132067836370596713336706616946902016990976000000, 76524336633212526915051955323987836011558494708590022999548891174114507813785471812761405838999011852593505767213741216495872000000, 229104464638821438373254891399100449739267237057296175638761640945444309759914365634891285972859772634576538404174800878471168000000, 605335558671367601610826051451722269292637270892800323986876059674878381537702316527386111533564246098491617589977417770491904000000, 1414802920787376938218934690955800329676146473215154033522686196400935902088593369700837073700305660096806158471814973381171200000000, 2930057728814812409190409367635122798079056341274872072310207686839617751428839447570951046226188406417417980642744715761623040000000, 5382995222628978725021199329956196177990046167354254354212318588227873970175449527412970535672801942612115596321866782580408320000000, 8777539488524817781694625416073173655172856263771425916114907190083432099513063408576676748163031126412099378297203217755340800000000, 12702760407251404052092821627588910350610287967583222528881466064369752967584815169387933657807855478510010657156452760308940800000000, 16304453406556937684826056045860859995394954005392870162347380609258877358105055137365764662003631126037143312576441809715200000000000, 18535933968205972178387520160484720537034129347626050119641010055505617184365849445703825403547705764082686185268436375044096000000000, 18626055172697078424649466112398432491147947266117692691852520017508816068806844999918930084854376326717177662634703005286400000000000, 16495326878793544717686370725128628691112666533233460750349314293754089399311138940305998389802703762032268265061475297525760000000000, 12824665429947496272869498434269919143653221918719673417332267828015182375709026621522928824462424435051192959536493111869440000000000, 8709180549437314547096088080519255300082415248844976657945440809375753843108108237302598636773073114579761756308455476428800000000000, 5132424366675424260730855068668661506031744194800489778380939785512321142397380979426262764551083565730495861856783302656000000000000, 2602787367839470287340001583917916842163586135508565463733101083612342616092918580715503512551499786073864894693378621440000000000000, 1123586531558101489072299950643782899625844139356418940035255990374178233825877767441009209177057809740652192999357808640000000000000, 407024682974559640636303849304275768293410101878430813206946856096222029699654789881257587229572694303666009931327209472000000000000, 121373103345215838015646429347484423939788934289867897929011654783303826027768174065259111620258634278996941704003584000000000000000, 29002682817975746539990481477557053405631389743817737643495116384593623444317223983465456938189008702243400875245568000000000000000, 5337870095429026853651523454523497983469271892677914801766814618225798600488312517341609432075260053415392777338880000000000000000, 710203072855073401722698358610001356833639043067613403824958792485961458913668000731218889044099847544873167093760000000000000000, 60785695636556363175444367988853389460561105381051897921867608279967887450184600275133259036191959144814021181440000000000000000, 2512654321956012514820053229869749245916034110188163277790496145689922704257208908891123234585469603884826624000000000000000000],
  [-23019971426907580376525596006805112151158306846045378149430770244, 25383199542315424461243071163533578758452185808781663438565762081, 754625147855782462201483327066510564707536181044979695857585152713175999503, 8659695245677649266775868827885765159690565412341593751865337148216354865364651955445, 14675005409782272004070197112039741024345119089964574478593047097384603524302247834787947046, -23602473902807884993124323955740435807758582275774608823382181362451382152364888652140683036421090, -1339523681089834847507853484434945352948861479492244151841499995301047165094321612019126709315307305750, -10824816675444179209019796069973418444899605162342875524096027343548210987560749616557053989725374836683670, -23820118470197916523441041956312788635574704753754202632233809883832333835172947991880586936616571551030596640, -20024154191175708647591582340771277975622439492354754883647259662110883764141996755883142753086072144817248404580, -7959349936144672869763022411242988806135437295725785722158434556451531879252235915141292648482125856362616329944000, -1729919572127727873493042706588535450163203953416122253054526812482629236108729602411857285493629888465174188251893850, -228097785451435403935155730308473485038452613530159429408616590393209753311139089967023343479416442756040162856636016600, -19704719895433771541359237806067249180485725916665533767427590110527053314818932892417717092627654954517144200922150567200, -1182488604965952495609906373842859902065238463013894189925456002131352848087853869937732070628542495864063696456023553104400, -51592920338267035249282489506270223826990253472932484418646540375313721159497948139043389584545954056646274823258805756090000, -1696863208463187089915546835249465649844742347183015678165277169067608035791959356089158180768946520311204211008698407590160000, -43313152817891130412460174212252771086482649005170485535080525929259571431921781673444168386074550129411429851278702839578516000, -878715314446723650615210431309456659382075749410895398802004533208842309513295139291455956219158690264088392176791163011010520000, -14450407552480616386888796248293698600184171719764205657397086802694065905060916254607841614139561670937241202872401086318796775800, -195818371980194861715480491751675497439453143061031859241739022789548970343770226925337303102019501315833598855773125453543605084000, -2217067570206448886547642888560311720503087691461728212540149045005041597984404511218534905804767534334121615853394466808735598568000, -21220396366671115573692690477587466761122156955134868285252496041148236089420807318295141758663710502862844884959958583116026999128000, -173429701272487306260963683832949542699842350035929457066021531089631351954870332222947017322778079406255931192354991343222018751424000, -1220705905971750936201206495594647508425107002810098294761598913757792607496705217780375678298301597368688479323852649771342629901440000, -7454405398795548257188138570295230561513219372173784928305145361184096763262349153261354747611275898088529484623868363393213887517120000, -39744657972892879780736357164721923641377535749407771589532698805088458905645251515270319974665545126484217340923330196226499291206400000, -186025374343081679212969328070600302972088823869486479476864402604537708447569972830349995042339086770505331634537548450389129842742400000, -767928750862499449702511140249320479730207717766739000998627536753536173218127729647585910107046037295392157318167132031908715236835840000, -2807086155359060085020226943372747935988388975476814813740040040067991755627693331300158309111439735511736070665341826672435099388490240000, -9116785948368825462379636884054732381042881569653585781983854757457522640450599361980571145769941035738116584089602135973620720379827200000, -26381719067040810159746756185681112373069323340654337542125067317550827131349490231208372189608135414065558263822296923607395947230796800000, -68177623308868435598205390996581534115939862138241092335802016546220594414013846969585770438729627734500044879059921174334050268362342400000, -157634879844099929808445481237321622116743251487602232975570571898357978649652612184097340290898463822273117715500285535320993379973529600000, -326535702252928543524678279534667866747242420699938846584213170275876876236685685613092182146806103800473657312758608938566338212356096000000, -606569746666893556563428875011307132418297203365450959725948681941921627015767070660520217414910811262255533226392806125392361138749440000000, -1010917539926737718021976471225302580269008180541415600590203552987015934168795605862857065810074773016422569694127223289347746369372160000000, -1511665904229048917980087774959067428238007467999027248508105653468313383654216845610438030175957631639398820745147409309552630293135360000000, -2027315758880544192591334918833227974054174028924959743373555502606922515880268714147210898514230986837305080661167044272172454800588800000000, -2436246689637400758391670660651837836450796488212522381158480901045125036360423653385666605065720374893969112143277687635249328966860800000000, -2619599143942381524228638746425643485043762722462594949708539997438780082278544048589799284516820436972536164836482581301440617914368000000000, -2515284000584154079017585965652830403942738813445800103641899773466431452026416476881940558760760472279800461985935302723112467234816000000000, -2150866959054237471639351645094556897606423706067375506541950333796514727315720407152042108365999377546694494565947845091087049031680000000000, -1632351446938413297305143550781738901165799898752330835358245050111834648883516245620424551635486680916698719239837521030534912409600000000000, -1094676027608962092732128099630277515810414100643088321378639843331969206543773615275449092983904899086215787338791297584294893977600000000000, -645115347191984123729085046652822851328922668915004636566203456949438119326717858541876783983324041006191941646590948729645996441600000000000, -331788717146794406638773512517288742628310520518933987099541255099948073846967005807196155169278511810388326149579227683139485696000000000000, -147623572469560803890595867750805314370604701678245658984197900511442611290566679326978740933708569585081791376010267610932838400000000000000, -56189482904706428400711333412055596539657445311348256825736603744904449668288836245120499551045982048026212558789489215129255936000000000000, -18031060809221271749252499054090770274096373964194584698155844256273201333892146643244989796467600460965254584002271638431203328000000000000, -4783807377662875209762057418370721594999899693918978132829196110439043080240365956435476404517942522100617888588552446935040000000000000000, -1021237831802024796516695877249611949889628119642757154517120154976366702408610763944361206339400980489600617043894452879360000000000000000, -168569148130383092769423033493404281261361893729174752054433714387735050112606983726648610978159321887671549761403381350400000000000000000, -20188452215405368243644479971991113141784715761286588150104227690881310737111207936086719297751159110310376858334946918400000000000000000, -1560751215530406268244987201529742903024922607533996872967495386412941672097200174799845666257696276271153883771201126400000000000000000, -58465176412555105895817854089749926639823849701732101980889391551416837115052102845480128509544735850586597697257472000000000000000000],
  [72656454250169926415787150071810475728934930465429943064787313, -146550871994676802024664810921246342963769662085316006801057995, -862364643152786808586821438375193514880325514993753194604328316336667490493, -82332663484351088778836007438496615413840031956063989686459671308179646943251004302560, -628022434378399872357375763776137566669633230101150697604218385735991129975267185547490146660, 3231430527116700085549580952243901015756037134498270510304523195708108354680294256944974393620502751, 472491022297547950446370029353716527665715476441924624749223223149524568176624693767754847695162784910816, 8476416988607953351973684573725639070485668621161086784532755301094714593324659945534819056551046239225160710, 37170793852679521581041771569296697265978243606604596905488045822445740285691340362782541489235740278169170144180, 57416855597112682597979566157924515103067887129269584588188674817735408686430639979053796524367450421707356210879670, 39393044487109597007578354594913538242614536656649570353773559955767752177933203356885308541674171262999332007816271180, 14069178591796527821270935941959420087348281919127480651022327040037557937956049146690250618293051176942982638213455090930, 2931035186299330734254076895447682506943296300752416203126215883668337884342239124963595240250688472548621983688203340449100, 387573547078103376108673313798724584192629144035793036563068467370172478785577624208879620887059267392641345988077050652303450, 34691259223328893653904300997771749031966049362101136493463839092007270978851634063562306855279714596683900440439747414022807900, 2210023381800912401873987243654365822261907842173736662229409434787500837179810140208299488708043467753867934174830471261687589400, 104272996089428888767132072341981247342931730771327181048031580583622846421409622077387896346730182335615522156843928252922345546400, 3762605527214220607561405489730106928451895779183909874435455380960031644479104511825256678077930860180349328390270158484033530066000, 106598326428491258038412863974886598226063969190729513601602970885102456932183281848282314365476067375524901657578746312069986732012000, 2423228923598351702877027309156324464447060620991082306914945906284707798355851132215453783032022619354439415383683904798851879084373800, 45010430551478819715916043657064939982599116268983767190348733391912005363273373250299673769372439285394047741244983357143714800283300240, 693691382546091564232015967420528159009054572744972072282591446900161373216759635185052964062942508868141388681944565584168173645485250840, 8987051807310235076615745964411067705927943575289600764364583802112267176445102721959572034254713560764031481721678007921869463094868072400, 98972394057841516199407673284982467747498793111998836948351085512772738158874113189395998398814429300695703822331946862010825243716891869600, 935470220025741399103236764610962319867714432706325426600407743501548713338766067315494455547244403877765956857685950625930180946992694608000, 7651972099052756736390894897438078590116671212159767996324519010787028248189465943927204786266203791143030538381599420474714613754713193406720, 54560122435320035465015526605618422012232920228350631918539267550083390426816481825269691117078479005321304636772211286853166159635494153592320, 341239398047497489573833358921253209918690333364415576258039884452188867563726860504613163875281125596448612617711128117079532054163415219414400, 1882333593715451817309863377219098707325376219245948663343372353864257445615037941449569085229341452804369734148397317993487026835520203745830400, 9201383088642540782349328405476803464789716712966164994718298988798894107699130499716315474198858258037480097810049040890503375403993133228620800, 40024401077037095845805222326230176560627241725847501993950707524430443624720137177224213549166821483540406549151117591502504107952832525326720000, 155477830202949915836935401458455215255967990145145963341380383233842846545206827760842241384291778184762986404815160298712362319525357656829440000, 541035274842800687718355852489172986844283584629849585983448938327570056993845510950475001758129447502665833858375737526155264175631022088069120000, 1690994832859130870508742001101517307024392744053215960200352945713593389548702182709747701112514473148858375335471556245115443662072973543055360000, 4757566552431588917815953924476779699853006218271578106792912156934002452534339694157280548566147780197541177624974748321344142944074385146470400000, 12071246005051091684053421963378790475697865696663790169372343729655849103784750583614111192399422690826398330834250080104770807370023316632576000000, 27662049621053612334454771522773943063364574055853858382756148252070088764583881138042102956937080114847338527975922824052276592116731090309120000000, 57315238873647846118514415297202899512335670475125695306427212800667783599757778373217986469454456976714393956456812835664604929255127449096192000000, 107460711010724206788465624894079948792343111119697040363845480598731543773240308504502361760431177151381429667860875356773744731056830240006144000000, 182396560276828819981630991676684289152289918754433998501660502395209947568249418472420690497663573662797309483391582415882720485237365729976320000000, 280295486627052604080794310299894048387559473961365804220470351690341809305034503521328506646648922474186614429850140327688380998113660562944000000000, 389888814956885679329519653797272104503269677086388450763194888822288608199924857595929068486341789932250933495706540091099912861858004455628800000000, 490595385997911564803618050919664557739899334132699000567843232784533810478869228198354868769628032022814416137753144320466916571769304912281600000000, 557861063930329038411226062113726172824417172198795185700834380926533254759993378365677991939287898361302748776183449532561773642738271862784000000000, 572432317104463108594821570379341957057634698954657462213755751533626993667813053532943589784856359157775609081256041021457123293087340814336000000000, 529037178038484299949005454899995945260064436562399664519276358679542995832516282377836401702539696785824065492134482919000919258868562001920000000000, 439284344378234224952100867869949763279864304845047958673981218024305043373937749184367015301714231750469422996709145423964985365434537082880000000000, 326711508848578752083232743252673497186762037444890112309286791939894639955995607687237995499303718182723813848912148865121231665006648524800000000000, 216811814767616507109226165628084209862215109191473816715758163689498985495530220299439040182270373567735310310296109060164097276796062924800000000000, 127777543242623640399950620626677005713169776671323842502784284737026249363326521460974692883870315691103583833148698866651763574185459712000000000000, 66489718016966545076643207182523033010108795379982797706256367847916068525515556631300072405640799009674290642746597742559307860272742400000000000000, 30328692327077153653490926793127129380826617980432937098192950200853476828904766161139850838841019560442610256022028293615162222476001280000000000000, 12018147825578448150801506618900311556795769033845826186442651453189789240176841502411018947503688343027864317798108436140431953079828480000000000000, 4090141175549850576207352283525722976540572727250393111454081714298689290320727315062318120519410764709353678855354847947511294784962560000000000000, 1177938124838001916499152867880388169787396489260586874862976941879577275292316441805382283627433913882739949984290484846978480409149440000000000000, 281463025324907163907200855324962173223072605393871467344560997571132830056867448565816895753592012034087199482288688926974962565120000000000000000, 54296032653842259660853932973964492803604082248764099335342470255866542703761052938906166819382494224278714944018374645533324083200000000000000000, 8124269998964024543240161023087680651791951214210631516760434487007218095990080046494564071928936014744211418458785707238883328000000000000000000, 884658544078564955947721075497901730610525516265718052386457416181473944355683062180392193391595964367283766665361121133723648000000000000000000, 62360385656486309778394735381323164150575531467535034441730562706232112240517485843202117336354315524879334888763753498673152000000000000000000, 2135748371101581191883655763566311680571879115878289948970124297337395966416190777031783434411312708525300323307489727610880000000000000000000],
  [4870084518563037038412005567399279688474620244906947519978015, -2329294122980136634526975920355886748439624480912877204823239, 985486343578882401860850537066602497267080572760635085802841157342391092795, 782783606436859599553044416938834000652682331372515179706754605300377292550790596251414, 26876420403762331823189849831625911046885558127217038495868272775235912182038023804826081029585, -442417970026631065934937805001313824854852884918813677114317805825565062759481809877491161336972878417, -166655457109117147726084093377086214822470473254255660744063115645623425696579409516572319975396557627879036, -6635757992423017131338675847730954116449923724639936263425299994142761488757179757794824767057083071507677112438, -57952051751399410501937777383708536217690153071261059283610612665696148343602609837186127082295001701200199378895450, -164272449425184006877425946889434113968504430257124222934893544947321783825738349008807152550684689210097615670261713306, -194112239300794909655279876842207848841154893068467491384339652731353454751236049087397303069778695172523911525093860951900, -113558421979779591490556664391948462739461773744485750837831118700403252750756741437949750561736272734586130400694131506224070, -37220634963923125536386822854792522642993181555639827568214768543984115602879566264462445359395692117520659743366300943709839450, -7493552531751525332594622829299686706304822509637192550321511019339286896953626292987415267346535512982197700215058875759380817850, -994068249088001389807652478537814714344175078906008438675254266377402955199170053202153825470484279366444718287956058706799090690480, -91779382693154097495907352043120297820841661403246684772254909309077131408698168945392108348427834746307718386445892179891364454763100, -6159726734986195965428350154729315022528190534425256399486307146738759577013607884870650707445415061252611253676542150471093654012873200, -311248534400593807405041101957450225452775848881105845375918957421079235560221679198615792206199779906504422107959996521069403116802590400, -12185793924749446100393753490122872334936623128124875212129836144729716302401677605065561322274525753412585659210390817501383212324412000000, -378554393588067775739440068434252162087241185752963737732639320133446293521609188377262862014430863336979880021063654407908990515148757588840, -9518609980223308967446840829054130136403117605522449554745612095869022262426170646505589378492317202859026124498319610336427679934581517077080, -197010836167363922964565415751636037649484683322744997009987425720269678007366843676194860436407655829299845983607904205139700387592891842680040, -3404828550179671537716966237750515223325122777814589410972392815659469458717299264989703354694121363406110125656374663064092072862254929412298720, -49741793986138452249532023695996621551192894310897503903232263575405664829704562276892541088738877230711376076317653586574256169154511527338289200, -620827361302217806775985157089157101151014771886866155784744950348265760781190351470376489837310627450227476216288682709674766140835512638986690560, -6680923609581731114587801597002059240484795856796458234846384778572780934665588250322163928025790396826013297481674325588486020300912105711822836640, -62488286441042052540340308318830329094588983149928126955427360287035300807829515291788289331365337268094695812287507983546508791918992812531861427520, -511565959683065782138162222762370772216301021457031381337605711594044470803634441160478590910675594165402146630248934618434123789126549536329111136960, -3688217788680062044844418481072842108007719593742746250779708372699037736524887904116598459923621263592573940913959423275710394374665006705445697011200, -23544610865820387931734706055528710784864925649572724838707835290853637429795095239542707488102726585778950944963521740698230139302680762235358999289920, -133719035287265696904910786028420235158141790636233401104631492219368774745884241044402285592801127664344701196305081636471473606561338704037594244758400, -678486256604694050443618076192111920240714301701953693147816111823949920699459498045876846562166805224115648655722425712204127463181415624430465349958400, -3086988581404168085721638680843161404300387754467574187926216561544780440492983758212491421211492323221225565103872221509744786284022076141364990607257600, -12635111546426769589621813951961677839422454947993632888739596825238814242721386837894766929165306981342948809284131186987814655877486370551362356197376000, -46655217552981546844893787685282875356491728983859851906170263986906794954356917021733230556792783683979133514758427706610931652099974231459863982274560000, -155798849837893275401498967550500601395526978520342691431786589523004926316718562628615239055152206451037790354581559116194003232932489003548808092253440000, -471507576519332484438711891605086365971753910266039763693506691626896648520913466914762308757838086901267332400428013410637621855033086964028675066403840000, -1295546812227704206597540338989265618731421505854546294847945684589714086840807941524058047095225597542941252625965936883714829402531713010645785185126400000, -3236737275786117983207351794162521921303516916295462007597717053173528103698328187411686812634910331850136952500324165040063711922298837296112127391692800000, -7361699794364958518971730727605804296856430398384455243726106122417450878329891664003841673637924177611728101015826145893272080191152404317165130770137600000, -15257113425451363699573677222128660895418898329031547042869995423769993419043057858652313804027275299139329323952976585077103524037210743205313875879168000000, -28832419977484809256309125112876649249623414742627475413708000052044792977787354177171830281028592889788130900100349593956649242593762867641172279093760000000, -49702648339151884456576216571439701434224399934710075088312086953972028454723277373175027339106415201144192697893533390014906805531810841367302870205440000000, -78167553978932017039717419937055668567730520973981880473876229947601951897627318246075299439011544312354032905339153188275889484957362972694548358727680000000, -112140312852160834622804166342473435166218671562847645811951257986939173707938839564959617264511996530182243617614736230687111819394767543402233636515840000000, -146690169534945879534485304181558130795424164807630982857823969114363538006042862051368342836623998805894173376443879316704848295148532968094752709888000000000, -174835236539416231243659426200009257870857798448469724772273776646356798471175258342586174318381251639278112554092892631404767128825985241510054809088000000000, -189665969411321219480895047860059151076854920809211779594847559479982305477601757654641375405929514759679034000985991522873311936672812592263815230464000000000, -187013115804696970272023761535971365083759164892687112032098453369529001244697337028012561809447692748179610997806160541611527308993617938389656682496000000000, -167299747238740437413138976061462861703587240148706929177943682448032726057853004302541159916174844813780206110942765840076298162303251485894438543360000000000, -135482638424835185074758640733934968543989197030726125344366280095964898461808068076339115133492182426843049407754241535235999546622675647927612620800000000000, -99046409298140046940945185660454063767868978475027572273989588855275485392474730898327687932018169620859143676041768828745358614042887371146836377600000000000, -65147988517922885970214411932289301657643803844824341813008844955374822671173724936768202845427004698863004915008517571160772534089203111865384960000000000000, -38397194041985073991423733073959783629119430115164501751935431746046522364455226744747741026528981765464103661060240312593778241059078560498155520000000000000, -20178296608717311172357946596564419634616845812630689637719838506337412801446260043216370162958071696170053337601100653891311823890498932862812160000000000000, -9398017107666404756248186907672884760217798424107456392074015948062769440683687876361856348527670472616441292083454021291426976387036357418024960000000000000, -3850680842004881635289389538894551100980828385329119113463382161834467678656760329014230015062265400218805232297537002033755429891613633203404800000000000000, -1375283433734955298640107557710519294909237960356970673270943967047199769003048585422524817262654119501092073179486253293127826872372829644390400000000000000, -423210836222085905045953259475336621744789599560708005806163049155825959530814829718976369760432052935860784284682096383677159745776667118796800000000000000, -110541999295016710897076872730890358328017992437864329076701909247396256964161839477777377123051355312344242066341422757717943040217310612684800000000000000, -24025338008480873853210308794382996237679161270864730830576358176135122467301768874652325371152022891257300468260205736763678324905282109440000000000000000, -4227225176618734478279124580781987658071635231907821254586683428186641895101473783843506490253719930274409761767825742449822996014510899200000000000000000, -578428233387731859644692038163188674253337255016556759262465636296536644225129404622537453879103460883887680582573517698514595084133990400000000000000000, -57743620170023270686102241469615034523834402021452169823147900241458681783819184131710713993040179195895190034516642855576772024677171200000000000000000, -3740552135464522274338865665894615503280016412078372956430026461559313675524859916947855538263317762162784842983811941776407636685619200000000000000000, -117995153470787284396260449626954910941570793257048229534212800731033631204070994764627180073909461697523556168297063405585793286144000000000000000000],
  [8051899457824406312643215871862004115727842698, -81960980502681998737702076749420893201722761795039304817412, -1126186400487850950668310270553481485811137430596953339979779898660531148566, -7442370361404104859397445054879259279105276945495189415626471626129011274350079968907467, -1150184619208933861563666072841602338292557982739896615095169465552926328958589822186921967162975, 60571857708232269993846475502371024524075627110170200059753292727266602317785317910849692534964070389453, 58781253922811003092745347362381795700288206145626354800743538700670438940744097349802608869514129905886640336, 5194187487183129348216748892359967467531788586245878843192551742255693840265401630091925901900477536865278163581717, 90310791348665245142863932182421716422361536193561588267194262533248407282670203050594700318691668063965431386763788474, 469426819107551335730210376691282247346206739080356895658388371219074997532851688871587141029092114722925786212549134023394, 954073108811406765979347248228571774400638370698356259148912693371373898467227094469980503776460646605415202983440029651058240, 912368040745562513365203915623371503044542753562197424283689946965054040120646386878299336931869397364987417223145436261450461850, 469141932921656069749891770634966847522441878326484480278967141837699677173500352862320799693067110169493541342327379436591446888650, 143275982859559123098244638948251039334291222885234281633581565550063375362757000370931419380962372354316850439742533357088358891585950, 28040865025150472822524344988194621454925777577134805489458170581198658064546878780648643951005496596412607822187672851303278850651175860, 3731946976303575405426995209437864005183302763408328098288195923027641055724584184138881729825858220377663755869749687758303874655065009650, 354077548360178416346538760578597956717254910540031312701440838492647932317989372024154818131487767570788899769154303970760858854698486714000, 24878703152240301200895100983500957809401886184263919591476838991370218395123507158481588165030885270868339436737649252545847748250495908557200, 1335575738845079492798708399369008328425949058993638216660463192796577635364406977457308868580548414376729252125768603775535112941824571244595200, 56213640038569189403239478801207855210996468900044970632144087953994537750278246517289367737304245301066522297297840801172841311429712707089900840, 1895579679344792553258841720076733568950438165656063903753594536204667468933665644318109569976360076464866684638907403479876569756669004252332839320, 52156633973096899700317301432505791327704169757542358655516669560409998073269632078988908391958193936479350711917505747959391635687722060081988874840, 1189353723339131773851558930662808538186925941411604437496949168987906411347937657176692200679957091152934985986368805747461623802603505076054385916880, 22780133930513341099735047302369143690090392577528203077232835488776168457514990422190843320235030520381349192841329279055275752755557311357467586066760, 370737236003567093494673427069130014446529609263041467454197642173207337541682206336975475348809186334024510252177223252346749244881044488363081302972480, 5178514668469245170178714478910954077424550076228260340546712942412462097548694395054805541852792938550235299751528825382256892927891716971025763664805760, 62630545216869626824974204010055888096684064031794568120244108301281559448626551254681082902793496807505252721893550106447317237924578703713939380616609920, 660929163763760181469614109838781901691348726475795361163676780099748160867262154906311904357084283057726983677505998654605104011427761255273633266433080640, 6127145585344391982529571736820048163619187748361867890325159989760832202208141604317793094487475463105190634323376652683281287561680070298419611652879988480, 50199513970354860359229201782588545892151628952146401547352448368665257799780176160985086617289756395907336591193783503086940863951771973960172758080361289280, 365413507065474303804042776792157868240641152004752802621682136391767632075928542017590835087148714137783680538069587406675176852081330873638624435489764624000, 2374428719171439123180911967853523217095358936524403822141509173779956821612069783711978455358746492272219943484502611805650650403810596152150995873183719883200, 13830567998475826973888212749431758117754119045370377745435237791608012112610403609055184099537302186261893764734880823186012449335297562516160720448879596902400, 72483868625670885097949233266009773986402183569181301096665674053167139582486801779807527904660272332853004219746690470830579041604265681444539851392509935052800, 342922771794803181409904793910121881301677983049974076479704470111755615815548730857880809153983457017826632785402100863797155646069159557890415347458654103654400, 1468842691091860159852815286168602273924111978756700323145448331296271866528142331963176602455221893326112510496542010849750591313930112178628267255851941823408000, 5710855174979744416003298578666626381052381620453001370649738426153757405449994171029009989191734210294421171768409925898556764150292392363947535192339677073728000, 20200498148136204199614645850647535091857148879177943655550714794852978813073301363907767816997418589314285572940374552348314425080700276226809640893224245553824000, 65136160434277110413221359187274335809991751938684259882464422066127925250040746263486560296990629899055135987025069488729369723137392438215674864037786089836480000, 191791831655234121456454892032790472984400516591748470184282024547400226044616665527558716525699104557664022844003976208319961924873049442784292335993214331677760000, 516447840834513039099489960805656354106292935871347778025193404708437358395207795169194114331347204049777859086784965911438549221190422585984843532674556536051200000, 1273354212936147209892877008241391804800171427972443553281894723483007238794926964683513358161048057576011949064805358694510461614012444769798367448988425593846400000, 2877651466063041963954686055774927979503557501380430922668643316416340266803957293668991704419104997158931398868425088830626599413316978406858214740710391808896000000, 5965378790143095095353017201849380364017795061589381308430729894868386835214244104217270148252279577731195389412448753366729581748704509912078108542234712345248000000, 11350112170666660034341473729738023382319219010335138446502199671434596874105484858392795131561818083599756265505011297667863534070187297366280549140791366149427200000, 19828206480171303267624540387437492553819202443225332943369019139556658014670362296873013054703188245177434412675101249561922684100683466978513094986799787869056000000, 31809264012955281695539609722039542248207011322517702074213068651487189557162833034691565935897606784021378233738557598510095956546697428515111334513937757608192000000, 46857764039536506362167372022199788586795780614652274314976798949734501979879877412719351742668148059107676617584522280292782644511118395511531139787378152050432000000, 63363619677969417928503375636033363276877748917983195012953972431859428901464596586900422147255547944935125485218747422537550076635303519935618156542399869485056000000, 78613787167377511799997093354100459341439707310544217086001921372830063274836870511483902372522248057877341368999162978127950461626834087669563640136809416130560000000, 89416609421129356064413879033826033864101227515247062094408981057343172653005401352129515529276006254673909295406299979758044294484977832894354645092270498816000000000, 93140967579647371811645443629049199790932034427441688789226111691491881680116531075448629260947203499724582498968170950042587408369003855623562069655854632960000000000, 88731821401272659209320710782096646551109021398643247302419070135741728489811324051558462151749011989789286702464128119038419568545769936124627957582086144000000000000, 77179782128713541344811914049584854268378331147315473559157087716883496850963690299706965588100889339138292140578516603242047103095937363366897952689061597184000000000, 61167490247010255857602198435628160720544156078146145207945221119388721502097365135853443629598242830990136018609966007187969136067831560975787397192002371584000000000, 44060852080912233051641285471183031340750151839646362222860025296770348777098738856512755365938571356725577953697504729581713661583379050315594233104497582080000000000, 28761205555672584548950365464598066920316196286787523438737615129062155922757493526650775926209900124436995743904680378990582714030830390670968557615109898240000000000, 16952584590498364102077484122366097048621249585077872421883673835376066540139344111579582584231558584383122698400499151459675024806333638238281888530890752000000000000, 8984355999432553365004050265637394856568803158735261630132061085359068681533269951048418533500897233924396157723056642399501758150680169005974073421017907200000000000, 4259266462544745214850441779216011893952265966656696406073395056622513466720255819727158649667109149972320320279602898374399386475867799922342830770185830400000000000, 1795102352591600152727237094937086518363595019590932961124745988329470374536947489600485595041529158068630314438090192121584606112453423198759911055425536000000000000, 667524708793768676173224957266061495453681503053697453345836153101295339196099845006333485634568497355771730738428729380481740577463939982818283731025920000000000000, 216976023350176717298044458736512334467222458906949396541700599604905689784557893914961497430026739655491233595139203858162955511417684214180126832721920000000000000, 60928660591196843323347379941721728456788575358488103264736622143350092285845691154383418296114258813622037303435139547021867281508661336191187883130880000000000000, 14559266963589388506944918554006650251535334810938139583281960811568745788661795527578753606914175390638399993594954235763960893037505257847725081231360000000000000, 2901889531491888793718776078843807885518995509699876794513556887603498067052198660834116420895151537207575792428636326669299313306461985461218836480000000000000000, 469321757532837386935261385577306012588958884226979784920828502820974504033864349442498906438252490524931060676297440309284603452728648289788887040000000000000000, 59160153638282945216250445566314502747007557038292756021843887664893526545210907966645069280791515694774872465215303235830026033033133403878195200000000000000000, 5452144453334214785508832187286976631196967750883063941530771205318992471399517140746781891575853987111885008324248715795170908695035727000371200000000000000000, 326710087922301496938612932550044255257949231903845001180275344753689832884289379293972012458198290792249320614486718681091899121887980027904000000000000000000, 9552072987648906897460873738043815848394969470855643820988815537237667871559547693561270932222217079596674550479980202613817340045417250816000000000000000000],
  [18683806744087142579532072835461, 2643902596860449898007879089761098311717310419209818795892, 1286974514571000407591287344811095356069483940916898716510681410488803717694, 70758861249366341000344992264036232942938147529805169827123341830252766910222412995299005, 49222498574667657738204323343773903603630815593713816287488245227256243058460864977621131277155012, -8292950832503721609552153689935697065236619827759040699128502949504650974385300307280365550236202765013075, -20732685692312817318356337758032348923442359070217774713255442577755950297509732645112718529099802997113225333487, -4065572050861164864527227329314202844257085188801811961720317708933764642493788851722469390905846850047745028533070487, -140705798511961987934323175950226289360028021004809449133498104344899208791892942009438105515591056516959288369426424227276, -1340561043512960771188478023612822356213882441758691391011510393053113588835021207604717885574380140961577817563280125031454354, -4682409862937111041333292779151385576694826637532610012421766580823485376280585781532396300821831792972205882298310258551730406150, -7309730268864462816392782354611630029558564792875751162769878493044221536329976732181215163920877955548937982352523720232541452473550, -5885292679404475936200952629914435657133346537459034834901589801884623971764636907706957466398278202206037994167796360111314298150169500, -2719470210354750677718645111187580222673732085977773892219329722343337965559682185613954047936989267312138184838791512969831359391772622530, -782677168192611994522167601848017298270255755021814490407688572857739644404652223808846602123102777015849584086606034565281767809946650907410, -149568168412766942593980297848021354255305792525712507657326849899052348080009981392245134842450780918267146905597249103314956218579428693379350, -19968938057092718757490484764826862788222919779695648160153500249746671650428382128638206704134751829602211310036927935492171907562118956806499600, -1940830485693329093809127249525118525382972923021761158539812758035477769398749292447436302125690188055912591239062127618972502545538814994037440200, -142023806849812006811342032488704359357786085724213857632229651970555556290522251409272971318282867253434858243036859600885485791539404807893098833200, -8046273727201158224816602792674619159502324056244166883753146515360391781818138170032889896432103657540537459912896499943567094878160755018412731231780, -361275534159781783828317177719890427626447972016793070970968949457591604069941114237605972336600625761983507352270533770128764764801917486048512821262800, -13112140593585170814746972953515860327423866684521996659268727662575574357054249771974820761624411394470153825809159461847525848084366596692999630955734080, -391215631574606007238171879335427711316578391794475273669806502544019210640307628881571873753149258435722311248813437952555652404725508901418586609911641080, -9735345343978209425122802817463693015308503821761959993666076763977567172056718413387030002563509895765427048041895733990790172419329232025924147707058332890, -204604305867101290402567592193887246736531209962831176301477290627260173027152147206083325038532451857857663923161543228286349165993955875954402204708319965200, -3671436502015065461718206280088218256436674121366803371501826632122308050218302229640214988361205675728955879592880418471381408447613609165384822158398831512400, -56787475397252702541404095616866264998237943538196237277255008565317736137240491352727673750194532009959910347865417973202735703952896748380864252554695480222240, -763486107421545130634583422301777121620479716684592033168829143301288577578739784103461800845003823960724600405490387596605830446125923419745002361004601716992240, -8988596206769968852623280819457245022708877839641434858855312157678055925126870422421358135593794637144869674871600887210792112477832080703781275440443531389817920, -93275736876217370384269805669336957601070898285223802429068300274171303904796971568683836172346455128776925163426844761449217660791903642907391104492614995248638080, -858141721611325079703249247892484399353637034590221408560964796425694060180833504833095889841422558533191587274394595721221409493445722240483028213750008411288120000, -7035822607858016334568162345181300528713758566860341464940845462978173677053870882708112942759740557694549311975595066699894440463018197942246169152555486061216276400, -51647238610889036513470638661912976441913799072107700907802019053654063598003222609331260178421580268179553944486957740371129711223395617711145718058241202376373318400, -340842646390418355286505431956232661707616572492510653247841952270994851940551683972937796369885590618465177322165318445845073292849040530537838229048519087191994088000, -2029761584861285712905508757206813103822331233531291309960710900342856120216771896924277455636339601493391172179452438741334797608924937933211993152534588277324388118400, -10943640030857857891711109137849829182871520872175316644595529037235045139585778372884559913650683918343352692171060463446537095316967069570799383638913351319931463764000, -53578984964164039479049061415569422029740941602211643726908691952568806978950044951993282390484315788277826724372983878120625316941985493417450380211736911377791889200000, -238834292556934957837166040082378902292225074896273773965613512752146256452347228381542040110051342583028579195135184380721181589822808141670548028347628863623623429384000, -971622777022391824187806761007149246024232715038904668913136845434737228010370534307669978648686393250022150371933253412405155129356593945575830757420689537234403650672000, -3615037974060513803979601735462983562314030796974098693988572678220754208054813076500458319309049792373760766765417427867737751217424634103568888633108543807727235695503000, -12324022433391556692052331907853732377443891378846069068508531746488454065983500342499249180804262162524179339883903137104852940752052060092316520359919824273304036696760000, -38559294993948144441483446398116659014910208121661362639218423899027513237265661689997290421132558563259264510677558287873008373834587207836464899001238326277194225790960000, -110882664930533723890428986199008859215751722679844959526283433215260562081254719580883756369046867924052822690078006153590267867031232346324098893038716416878001848166320000, -293420623925170301960175185054802988643870542062836302688910670453460904510272938127370173444621214312579474270040903350328828690937977524327772924585927602594370750401600000, -715256760464226399030368161887111703265406769486908175785417396783396198187251183455008102498350230996594160141015316412348868498090045101785231303157278292183701498984320000, -1607497111349623097905960235537599700455264420756046423094422511026059798486557738277330108003688239205756949231127921613415237352669583118797123920957391518561781691537600000, -3333117952987681158193937291859970542149506247214273313577756352058019750840955377944527655357875012372621235162973387084347237187225455982151536804432565440252059166323200000, -6379445886344649320302260679661195890203803723679540715306982828254164719633085085828224642497873097054512486425411458171105567000361617053482717693140477985014776458915200000, -11274343849629190984114586921472058635749543514733327319289704079844841345253914183439999517843347508325381567555972547303652460385764125680060427652414943195097049997465600000, -18401120029169844132715872213960609739232941500405869969463642421786156358296847893266128159647236590540578549912851219140455715457962404618928636705261184036135744186931200000, -27735350578189549036017186042616391199085121263909276970121923012581935303904195432058236223675367631786624615836938098584735688862390753599829804427298260184195448486400000000, -38598654300648121280436883364012434157907974086169420336600638263314249407779423087438409699929423013704703352041538207593752549134084357233235606179069374056260451212800000000, -49578125764878310749132664081331390305929117340136296290853551917225462162409112254272899799923109141541682922407717749210506517336093226860279132660418138574386836633600000000, -58739599752538355471800872117550458883999708870454229944053578979926308028085841773255184611822730688834389048522982547029959113173025552175754680816264182102039817072640000000, -64142454660143822301847237834706641618575965044489137345677145391173778949490079034311402119311450457126883084375831704974083771412250077582539452821361865052983302696960000000, -64488814948907721316749953089438648971979661681867407200340989749579022630079260701254793868784695627537442801130615732592139046902357370776731823117905918478607127552000000000, -59619476057134618726637659251320661388777154930733013292708952021100057697031207659158931153589233044880480938585124038976820566098396189722574010158025014707996834201600000000, -50602943129749269305746138690114553018814695564106642692716198323570375837509494813815164280214437376001806649453891955095674227381096614332277316445522393973559258316800000000, -39357668435229487882271722399233938115033290445004390455863567401341930337851627035092503546655479260729145811758808319098767118302845001155143147005540401115690688512000000000, -27988219959960318832480773126199877636993169375538100972928590555408639574613826818894237896319475634433175212374032250048166779076774035570266324637626878184756477952000000000, -18149314826629435432556613122184185270822002751891980489327090151068910998949504982000880905839446880706127969168761914930160206312372436603997764392821429713661132800000000000, -10698448255067218069550690267188159556405303072081940418868741834333251317949314648797154810348963917347035666847213981578577604309296072232066670115116463789150371840000000000, -5711419416194265071384619445896856958074925416025298309197374142940084031253229708535252917016692210908217221733995304423098394689407197568614311860191540265623552000000000000, -2749263297829969794173305267716368086126677404718574706915231092894215973245498411515621539562134911742038251070479119758234879035183787641010390760020164648470118400000000000, -1187011642862736115963106006348481824465909457584418840252969151327083504919359895019018950950577968517817382640465746985226107167319244545057467824405894265411993600000000000, -456789454511691452118803459036736640425432609206044401357160757161261719775782043447165596569529275513067683217460750205399976912822333748393162345403291794931712000000000000, -155477123943660045014445600962323364588934054418235544985498315605884477079476324879637129295824157548816121268537154307737822555778883531577816900032640020643840000000000000, -46366212078292028193641856884028523588673811484342615229996070290136072217815280815228092718691248991290560162282578514847247027663410953113502915316045053952000000000000000, -11972264465444077195530052752013320716078885198286896578333515312478708180773002946867593092725630108063590593816946348298695991257550546708773961124717422182400000000000000, -2636278897626316530211190943123569892631485469424239486449203707309524118878765467666005308704808857262850774302430988077688037902058608435796831715228574023680000000000000, -485202468767150112798205471817306235540257297147951323572758605717140879686529947636706567934184171990733678694311584660411119638728207778633894476025692160000000000000000, -72603774888876920081811410495212983826454620197990588469873047195595526393315048988571188016572677224547226481289253508195217713796186747347065999914434560000000000000000, -8483701721380213732265928959661883506622362751170568692934117647775061428135281796800045795107945066036588700702929798712192889387547124958746605361561600000000000000000, -726071305179442076883275446918255725173569035836042370819341444464425957680431145342529233998970226469196651304737130654770413741786915479196427039539200000000000000000, -40475048289709472905388013165257648857916926717984597673945285292337287366381078531444561081554460295731518746755565433855619362124618461049128799436800000000000000000, -1102714287772082952073940624939351472643683862806994123488367706157732214487013104164061603143687805065049931857239944963551267421697206311788216320000000000000000000],
  [12078748317179522, -85287180543885480580899326078867905025961785844884097323, -1470718702017508287991274563314283066055600073646132473399738719945907719260, -672744865166951177308023930878922265704575131429748744224057201981880488314446955376570331, -2106491677534924188552845080915830696631120004029976879629958780582637699228402661573198793385663015, 1135395862004816943201170038247416459990164485982351457051832127942235005373840415874781504244234143610203194, 7312590877004072460136925847529039817301208722302017969659756487280392172944468166537996328889482077248795929594509, 3182110961892331460597207926535008249580412100323378452442903849072227754179849167871299111218846807634594440777364749412, 219197136648892645747349733116441527905411620883500343873575038422063210073777045503467823045123711182487070900950292912583060, 3826927047557191859754221170944726383773855912146909846847930923364133249949490267450264935359579642964324662328903092912510614229, 22960677105650684101723154427591300619788273243338546613399661938512066677521949198092284305688273947064048415041422076304804752196100, 58463830021230682453996863702679896250819243101907556542353290147602362979437445572789449244444635008562794594157614107520866878393761520, 73607618510866762482762685497987637975378329269656992665497406307924989450994418683773242769895748913909771318840535421629071646786407222250, 51369683015951259813509384205900637710790186110577236620116915274994863553206235235565228488700673717191217647910843728542162910117725194147930, 21690836746912399970936295321872176673795243306366029130627055243389936750112445967195585415855845951544562054039758360148710190180614209306822430, 5934705242321535483710253218726686123509081091837708611275841168292310704966525658390033302642196787070407898519262676720918113744910874837822397700, 1111177614294150648230721444183850413506025797845009416944320534003520884187770267142786454571357830171911350651061803971799396306712031772953012273900, 148798546726529007532387260486462877251322700473804912054108363434286293604382788950489738782294111626901092296685137393029098535302670939179509953371650, 14775811280961054839076210076487700653462444117385900678130441270870502058273726019264267319899607836233921098454569841581776852498050479400251301156257700, 1121147487027050771737434778285245998420304837078570846757493458386061896033711441770753451548596065949880310047311368988117241409195941022261909063366939540, 66656382924181041476403364344084078718742444908644856086764909204345659757979549297367514289761868845777770911714632622079012757907946629431059669683192005760, 3171856268080581094394979388994727027795321217774377295224695264403891257620859160610508951921630714656910659195778296558618307296307974435772208302512755460260, 123011429347771545023970041829202951787125275476499083524301093261332351114604103420686209442403636752882988106428276613028893137529439541379119455249786440525680, 3949101883049784999538518705791792222659919712909530666822149655063859410651116453900361211062264923586051294703836445653536141503235924562005175093606822603068350, 106370617347825896905765542625199613495067755700546067406614484435693139713959726837283941591457196846665043239529376180320355345328175315518341829666332683371289980, 2432249163317434526131571382509134499560415789782521728689016212063667135044339938409360150567978234228376654460185602539589989727048530469446236230715726011372675530, 47699714598232200691279651494026996948813606596629433578862445202289787217387080379183865535954335971884031290454832974240773438673000010130069533429713553474355301780, 809594290588197569484055249070208391301056864505345670216591383180866231567206110258236196424743803978591751536022865470978526667253180773635548025636676348613840252640, 11987533577347573193533995122052694449547208146629395080891404761189414432538952840776384411923228182814586605829109515267989755733604114667884487895241244306192816851600, 155947795612629245514083878085019203378780858017952574589749776816838883476538930933367796390543850929136717942261528770123433617822077218438958922607395106431855943110480, 1793721637967980698859299225850684599332734000680077848827814918783233798002794136535966127649822805972359608976077688154337347537589545519149078404454817455275277325736800, 18344431619138682209764668417084172471256020115171080519136892182557140998282749001833582807068137595992780117409261931026309609574853873470757504361837779895208889570130000, 167655782523764242528029350544812160920645881184355941531456202235409381993893171278835200586105962191563610237071901569899905100210031337611286208238830909385696312626362400, 1375514708303317240648817385526515172755606639751869661262019460122398962047957675638548958500505054925513686842857088721942556164913543779473533276002032222355596893612730800, 10172169257560339161163824275256829367838932576296115933185235868742533862399413886229521300221369820122952896300288581801411661571436293980674017656608437648252850252181237600, 68054483246898779468486523718267560978852209664110757129220758615894713364590197152368839716665898880800942791662764115714692372716774354902470774626592386979401743082098020000, 413266947098794308173949692764936528659131247080578203155688427959650202722022561586402760771786945007549005340337553212997283504469793692781251293703845371421823917831762552000, 2284704744013050958953077223902412310263407805685835341426244956607098570100133820785883006496620842373024018349193581172405191391847444955280545301281920657401251718774504732000, 11529809359292442942218919809150496919198811976071403976593633687600653018183531169400102366340104373735116036632057344625776591233366812336731872516264159203612174462586153944000, 53242457560781361883964819846370985308474711879059130915873604283443747260325433734816522989458039895309325287780892991700202930646915030040240177683824907455521581337896663085000, 225467234992303916841756845884641165416095617585299056790493201015737519080404864197766253010177118522069705702774202992178536544342589061183364254647613039826451923356111472890000, 877296425114274107026475485350916041365903890075436761629235980259103027990807637570469325093309123147137640153010819656822788753097570199263948054132929545167906280934471699815000, 3141992371647820372121972347241981387651677533242549676509895887225294470722242293084077290638864330118352336954609469016193745634715847253708042218392443976797279583602450520510000, 10373715327709187096453262637555552106467421717624643358039286110963158864604100837910416244210229158046919337333611597501574026402056681738666614861206727647718316931892303876720000, 31617690494690296954160432762606143880423209796302486769605719913648886954848328725746322047351030459364299228144903231459869676350933242801568965297670148388719429487029696721032000, 89066581796470657394612109762234099238318753069361132187269409140850768363266852940051964111205494675215434941601132012574597937115319761010436821723754928455603674700376592906960000, 232134731414964500578467639245499707532854124574595765983181368087662676633399661566258963462613139315553956107625158575230825976074372702306345932435894850596710814698303154982720000, 560261310752145810257154707190028670495602344569950461004355346723073404658789441162953598200125463711856077387414878793133673260499023691052273493727563477468536802241176226687520000, 1253099796540038417667361161248116028203837698082154813769017230039838108361620844954759101056163248918149620501780572393402123215621504931021377214591492142960729587003581628008960000, 2598849046132550818456809610756553459927940101099260143500509743879335484137968050903269131928635232867808793262901894566754158354004534089057173202119734963921344665502152940480256000, 5000002196571263009343714107009398312174549770754071676137527572727216152742303095988327071340813943683642972193590981337628846731236475926752942652404673940398937923613645553981440000, 8926565467091183572509942122985949987881998565519463629646611355003007178752672085995477888711788470546988814630743732432768486802321695264498857614967463877259730646505137718873600000, 14790834769252813436982630184048659353828700157113645336769108032920347246929176683365399337754230323818529685338479088275348817098111311353411091598575983641284472541337589832806400000, 22745786592083559260069833972422118268728869988456075769423305340666663050135289388101496702527560737544255974070801704519320883457615206265721267856548123820507145538834461884057600000, 32460141876445285661398972359529441441149813153278579333396141918423792447887998651214216758787451439689301007706648432687921754363596832737370823395273597581338039738955175965184000000, 42974935580647297699005045313601640038004714111087638200931712736584990449400661753878390124457410267074492148050748625753907740271492143184720962072270900235215431046164685190144000000, 52759351420417895793297511603316302213762650864315948043869980833538999780633111079500876274691608586470167384974260564087705501230164267581745011537443361308544425712162430734336000000, 60025087528556279688118756559087635383924310613898575879904229951668578266019322699828735457151910546227910575942325968100639075175586940527321713865821380662241322205683457599488000000, 63236166140654112427253546213102535515179473217516937147964919786167770656092598921650297143267040452009705188683799263838634122723209857626114701772330511970660274393277359091712000000, 61625692068187280284193085167441081241516471873131819036543012935693409277898002728359237154090961653655033334953385576803386388847448440907183578416268726722430057175784911646720000000, 55487046449724596888676294537045474784755030786202943044505945981736132750794697057748706632442160508047108968337546128334025293626145281571863116788598233129102027130643123404800000000, 46091477942756772092753709608732548895417878939448736479736760008450567495715698746303614586106190965262333121755624752434532722019285650633056381554437677716954040283464880947200000000, 35261263410383781522452481679179736176861065221052799736931761629849929468752740464777327523836899375739366901356217236558456742581931912889456175857900536077512456161828451123200000000, 24793629374719261619478559033353937927385674170016101747169397163297022346108834346252152302216259769073313110901628769605566281894371986083227307984605479050913532457076637696000000000, 15985000276816445593964994703865073116227032383390363668584778869733473308378645507911984657130893384266203167840829768828404464249136224160944918205081045344916123575101423616000000000, 9423344204247986281757821215992699398681469923091379328413968182978511458438159898523113713542906019797279711680518394268100238055381774339715926107217969817177564385165967360000000000, 5062911346274395621165174950721543542202376801215695083462418189620052430246354939180075653935872951237140000737231816458886762165949397504621707738448061831174460168307998720000000000, 2469649410236106368031193452390726868153920636330290468219709883640654777933000233331851166163320109577799385777743928321787182072352121878104253353781617517375206563748249600000000000, 1088802511707485454236014754277252464741815315851384345207176707228458072658097094988121324749649216074345852295176609497803448632463916416407383819454654590615124949860352000000000000, 431533698790226771653807577778972306825071301381775504936709392262657615771345977763731975878526738880584435385032093408982708587953042298722275015958233711374580445609984000000000000, 152772935542945671835870771672277343625143744408609306656784441899739327867666029878947993207101132319382433049547212459341024790536895170254535301865729386688817053827072000000000000, 47937102326081981009868588854878171755646915794192085952234554569212308517459873442137699457335953955012964896321632294211810640943806661214209513877710570170398822891520000000000000, 13205322765692046958419488745021162360269114318299808493559116722679247427353660551935991519742449874739655324907738877696013675634471439814405188219741666553977162956800000000000000, 3155716617497547275100877735463346679974340192464654879374216028601659145380377554921598078607243850191351314360945579609522576199640399069870722807195822477022246993920000000000000, 644297451891245992651109573099724775174868787540129815097150528093953909213929886509732293956902828360623531157599244543018911999821381682221968449150674380394971791360000000000000, 110143584960512459849596569853070763365070732275751883338269698955144646622216247158904844833768437079048076048615164839395405133575309277605063076994652205822771200000000000000000, 15334679948219708441012864956478180776050256592864481494115205027828683937516485308955862329129969185800045741092998508183217693775343921889051085039119323837235200000000000000000, 1669899463962755016671482542433620485658406031722312672576325089812325556898227906397304625033422875018912222725610112099032450298960387800822339646338669477888000000000000000000, 133400404777899838904237473952459550119515489766982600247017688144348468404382536683572722660273245222731719340129704681210447115868343880182278825618086821888000000000000000000, 6951787386910007774618365664324352814936881901124133440911119257420068187355285099415612313379840397517650218362231159387510338622640863276754951071737970688000000000000000000, 177311817399219903591907332935335567361766328778597747314733439613880544228713364439478124492114422689362250285049778353352100840060012852828186161016995840000000000000000000],
  [0, 2751199372383402599383849228350577581482248616018287671, 1680696452007895759815769388775446841410356706782224070008916577129576218857, 6396169265832174402659135165048909492991383605025582365913650284570619182237025659591905681, 90147946580879245299299805835690150838096329239770242828105424875645328247499739602738961071565912872, -155448139941176388638841521712358425744213305920779411631680361736668260207329115248396444226465647468670764954, -2579209374394406039253305750627742487539027513201183709044799548563970791968456770011596111746674241601421242845519181, -2490601804543568507529444689655584442834250512651598945156834407084843719467112877073630929966665945496147905588471440341082, -341454553093830003889973208851276989712185042610170989816684239198947853349368984903669371181885509384737383632412066017205877605, -10922678648842389865564061463592453176304223256372036629082041524919223241673706171183682107137885378548409182798751587677952288066655, -112533871245652919429705554681790090621102978831237734027893707316900896092545018370999899431313945669287726904260918958936673348040656306, -467107487392989774312812358982643320540686521885726383128496496175901683402612939712774764445751962076455973529387899649736001389344539221616, -918844930879435854630025614011510802601780213424920753423164553221864484686556453415895989756601349498709160775997397638183279814057049301213310, -967278219852899964731865613277114665836339917301794184545186995328589282505852411768451359446345956377881872140647412440649428342912943696363262940, -598230188593834032840940831488712642590296672272842467299004224546932582850316853716261793816798830843728703082297229875910039146839182372219034433150, -233853190511469219544937558725928754879009945520585157533707983527263946798682092506622235910558435074909692301249929661865453656010036810375730244686440, -61247274251906986120210128931633774566004642289918812385054891593454746445044381177229461589742647969258338385500677631605776679574771374959427788680396890, -11266242994745707923924846772051510968655448426293459991383058253350619754102104750574657515043289794664544794453034196248265048582910678761726890170610172950, -1512902142146944860832505337452594792869923694507902061467084385405279316035316219657553861810402287612875521345546966875833908043172322255229997549966795946000, -153146825942163055500779585891932826351239321556331046065414950638689003092673905881779114139168384426704383024369105109829081803690466523084914110011414020114500, -12004421803255299373386582466640274112507383858960497717241011567786130511399937085506485750515145019790591542484543805917693256465003302168752397192595434881589180, -745388308792891313149591190465700342807650227981814620806352644500242006881177523653425102693984477556177556144497810364885656689742377334817769674650885082921407360, -37381176317499893937906678278588238860118616924233982303366465171666472998262196390767165126185775506938754870202552809920520210031971407975809893850233483509542594280, -1539537968834373204052321742026417105567151048951659214029971054603998165399143860198161134112548353003363580831885534174639382770450683856322559785719557801018937044150, -52827379992718084202844162620672203253655344902340399914788197462380529982743736829351336785558191764412377374259800138187541160729294455398427156015200679869866177091050, -1529376119360145045756964028607330206336612334620107668952522498725333178051130939612314120017663054282804640367871509653349758235035147702644922339932989246266634978414070, -37768874737127498149983517648998230553501978520739503174798248165761496154194307071531704753448156874532417662419362201571031625844816867687127189253127371754234973936799160, -803386512721984868802998486117305110103341041785832921871745695671019653341553378731753672818145521566193172407449875711340691316309796086579324616929335990741597894736562040, -14845882383128859629482565324967244708858833629734553951227743907212391091281111131139307797008490164282046496708982740138094060272915731754230759506848190351651645012511596000, -240150096457524716763101498866238938375204982028090887101573076666848525565902544290517815606716500827450059234944169696470020667620431424344945802259077994430163358572840433700, -3423739998468835386226331198539515572400749395416572456782820403865836233212516526590310641066637705675738742048594627950954519802890424244043088622291056046822246417689847442520, -43280826079172939712508735812569127291409595008161239555989978418435354161765642788109583391346172261825577977281350690643456768202459240619858479910450595704580082783097253078320, -487788901060267990662286885878139912007299949188028381139461455847629716383232033635201633637869257488707022042009049609910982313619516365140882887584148875883007332491246717273200, -4925355119318375806660746632290184060669530601295790204020239715873306903042789341971863851948974647366381120672238767793223742379313661269705486438916464687485446505027920784635600, -44753921093685751497669403591260877247474772780987600588181815188874958035058990419613610089172643636293157508984869288896845152390656257024364298736463864191687190901701528802854400, -367405859154811699928395599187962682042396104092667347634436976605570978469949290307227371181553538692429809774785703659366077906194611917297605574667652728984036846878158062139330400, -2734961787091045896314214935356124165060115951398139777167765302758162027809123125142672665474936756579675806744644115111495099471471929173202114044166045993687964133315938015384218400, -18521152144087475898448046503098062499397645559672717929933338135498687046922359343357691866854871430595615759361940960106977345888368173087104759130646087520186155341047212200210224000, -114441919911722336412354212309535787315880257696216935725768797603253711443554743726040701339837391288098573172195809780305300772429220660180959873116702513201821693031899394004410368000, -646951646684183281730014750731808831632875331295016761805803807335049986761249874964772056790184022065090080683381212420675548049649908488942985960100186522635129159557853227573352585000, -3354196966254678415677190416637729523048158221976896033487308232891157265358122178523547268403174468153916262100365189811163774159920923145529513768946282751710155215446017253108485298200, -15984414508374271761123419805786410318566460380021683728227275562932473340517739373313486258428687738469054499921885279823850824413952570100644149177536278245562974502497427133360218388200, -70156325934312459370759797842411578547529287017554421702783624212137761668566616307319005805063895408234789822969771591964128910902729212202705716680029095237553656022127021852810118220000, -284109407383828904326135212649865899068835307379707589051605528866208147932042295613012205793526492739411844379010220022314296040692252094769298491578466019202128772388254897489221023132000, -1063315617613854685329886864081200893604355383477336170683131012347166233671529247040174219637173808147533281269192010087286472364600494818272420377826544224976582586744488932864302609544000, -3683268517153342930568816777389463745239388121938759281097376412125064444078598110761609186352199268634013747417782810645927452780087267892983175923979245863117799709767202920444312875366000, -11824103033796516801655608639439576097335167126876041418160294748951184685583006220872736990542501359954396245365288490175919179031658644361459490241358925004720684448977686997901852345396000, -35218574540813784627630617989125464900351037122244945816630882443209946583185251258043514473630348204134150583430705479427566138174291921579294315024887139013479825647184532481801629403200000, -97429063720998753926119791072045194340108151468527553110137697344153175197354536148231897043745248288376511409409704807660830659169269440486452338113784241311878704902694494224370721507520000, -250556078971656983525774799731577982128475105398752533712236583123552889996493497550000532754562063722900029687837661136544329136009594532804205795132554778369643888322888053747457439216080000, -599448260437101661163081418076419219252277834613051125831062393433244037648894793634736507195920325012325015671805788160201016734809521707656669376002974749324897721001122318451079827614342400, -1335074193367666638138888893530309830989538674793651668222507863392350295483171116037210349430829983048773237610039307529461583004910072224350684709466654405146882626543099744780882711425254400, -2769425978584786336427998732751875665473925653284709986116069035596530254252963515935261383445420509414124626978485783906524763719904181982474038670358807586238226582301398242026955821006208000, -5352743387419589259383672484335690144240779373713522992331421331754483796197643749495301712660811783080405576820294244929946222096273429619014948413508755752783556408666489569617830082009088000, -9642402551400396501364971105545385297106632844882257291148011492967824377138609404850998291849236508988094146551561711986137210872466882687339080031599662979638196023505443624094494172502016000, -16191393824078662387850333330112206993325705545351279793665208836718654225216864070647441175645653252892898525672890899452435152008860230955457038221344512928543469778321191999988139315216000000, -25344796748169011781164650119573376546688826881128427656572940861495754480775128081826376353454670356036334631001047989011681989298481168795335226948899819573060716785675644247248406364134400000, -36979480960788155120867242972946811770230026434179342981881411663847033804535012776917086237681933683515047597371527176332386381716078465990286230993415473850416899159468709926574720724326400000, -50281330029038843848277826136518425436360310142529521124598744278593517031356234829509555696518862246213056244278683558647464107409539428819399587768024497196153919837875719272388615997491200000, -63690639409909394592685648970718733662447012363107613091153766583725740188618940218631957908948248456805451532223122136820083543428091741276433675194090925487089932986199917134208811501312000000, -75120039996580790205191294046105716089256014671817615635384962573392991297117661195157793228434155822303585933327920767737247632264231945783873789218070899605884993485546155359281236807680000000, -82446375076896042664680708303599617292204858748244192357451613584921302436673324217956260631874927104980405595453240331292686918916409839235233718565807742673354754627103786108227363353600000000, -84135293179573406306549813604091551421680003248589147778204291257006570003341912068319731979207901478910427197992062315889756333899004191945424813897257486837237689029844818078719987978240000000, -79754745025547746446256646710106633851609560510095960229885645070452068286613868167897638297587427764336746741968796655872016053180291970045005514944400885350385853519316049755791513569280000000, -70146463544894886326329332709796727591680338522836031802944290621369629515609903723704188198452227544061698296360552262859554392963822030609535339995583033347375909496802857744392722841600000000, -57165656297367754024214125821756754487673199109199602133481769102105210919177689956177839987367674103585508912739470541587607471256324524543976184960585884289723875272280000459599790080000000000, -43097648178591246707535754547460985350847177122804798419122471918895710470386389584755025004308165059514629152279216057730321589300471075968493592883144176981231855098447051746979250176000000000, -30002436385463355700574377619812712662895835879514476016241315602197234332952517316676981984445161782684224133084815759251973796522378190294696950839187220818075333626753141210080509952000000000, -19244681564693358065407557714712201015252860610114854756791709083865472031529170336975725014373089519140815982408000652029454264780182330110765232120990952994490336136139344469626716160000000000, -11345780881685507119604695030091725588044951302836247987133571606698565100544342539017231490978314160149225243553748556794536540753501169950032477625981300412404158453502346013210705920000000000, -6130173230888183350168025656569519850052615888301867352364529294342186317445224510629385368313731999243685227067847313780974737889444749406407143627422828225716053467613028410648166400000000000, -3025290271412264938953764482182086693528970493622424792174277323796086751717342557277218487427149501469422681159406253486262688434366055272608768221111679729176937458272462247205273600000000000, -1358359743774978209849045660047193682836486672051109719187127066067395478392681564825487620735275439347561129245327619386152508525446905053113300010837963032459036681280831448416256000000000000, -552354603163870797169090039026371283480906390835665628512228028368812104077485912702684158210308069329847054354047837726513786594015059649982321939469053745708175524038664309702656000000000000, -202308658060833954372373924527669890731600641679554138018659692548895658463622300222289657236515158950117657016678368513378716041999317093655647271648833522123477008065194379182080000000000000, -66310978051127903985808653940925362349720514973283271843555846115136046204544200923156922876216461040559886232929390605547118044128180087925576781085742757933972711876598097510400000000000000, -19298654879401833053678900775024038199156215513135776263443547484228343508433899427849177429405352399286171509302828725971625237575894215910293828086246492695756904409416833433600000000000000, -4939327489658660651652142774826714814295767098465448001358081909470645181420124409723978701715213304327432358400558270993386406748621393707802428049552743945793417772675406233600000000000000, -1098498515932468480908541301178828202475209401279525083391631451152808951748118131314627762074025635151984672251094776525824932246976763560401859031617731956432238894494069555200000000000000, -209056176990923007584851139165536675853521370299321808068399819628914309559530490950193036211832856761437633472216887941621828916989927117080766475268600172013553454113082572800000000000000, -33363991672606469990952514339552960977645183626389723912789360097289931400901778164823589895510486751983378016426097750821260667874928977524661137737587768993293223578828800000000000000000, -4342889102495833211146242237902328769775182901431903885167592273494577139285626551098863267821629290977409090143125247351052549749702629195103975950299485533821830404505600000000000000000, -442791948822519684592947209193514400966470584134276232304830629315370481559207836692352929732190297251866875374140163966276870412982621751339571141151102400925272637440000000000000000000, -33164257571382442817340269014272214544335671898094009636525587963653350156092420291298848629821698918061293021749326883532195994813215470590570739880730730051442311168000000000000000000, -1622523564422385353054033556813923419613590568778655178244942917516621726007649739902625799934331372184994124953797887602442292454372037772407195596683535820450168832000000000000000000, -38901964905159832989198985365282281157701690760374136658291152691879407925636935866437892893560801862597519988442138551507803597371275253517499350769073603744890880000000000000000000]]





/-- A certificate for a half-open interval of interpolation points.
The interval is split into small blocks to bound kernel memory. -/
structure Checked (lo hi : ℕ) : Type where
  spec : ∀ x, lo ≤ x → x < hi → ((List.range 17).all fun k => check pp qq x k) = true

def certify (lo hi : ℕ)
    (h : ((List.range (hi-lo)).all fun j =>
      (List.range 17).all fun k => check pp qq (j+lo) k) = true) :
    Checked lo hi := by
  constructor
  intro x hl hu
  have e := List.all_eq_true.mp h (x-lo) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hl] at e
  exact e

def joinChecks {u v w : ℕ} (a : Checked u v) (b : Checked v w) : Checked u w := by
  constructor
  intro x lo hi
  rcases lt_or_ge x v with e|e
  · exact a.spec x lo e
  · exact b.spec x e hi

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part0 : Checked 0 2 := certify 0 2 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part2 : Checked 2 4 := certify 2 4 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part4 : Checked 4 6 := certify 4 6 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part6 : Checked 6 8 := certify 6 8 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part8 : Checked 8 10 := certify 8 10 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part10 : Checked 10 12 := certify 10 12 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part12 : Checked 12 14 := certify 12 14 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part14 : Checked 14 16 := certify 14 16 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part16 : Checked 16 18 := certify 16 18 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part18 : Checked 18 20 := certify 18 20 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part20 : Checked 20 22 := certify 20 22 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part22 : Checked 22 24 := certify 22 24 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part24 : Checked 24 26 := certify 24 26 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part26 : Checked 26 28 := certify 26 28 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part28 : Checked 28 30 := certify 28 30 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part30 : Checked 30 32 := certify 30 32 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part32 : Checked 32 34 := certify 32 34 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part34 : Checked 34 36 := certify 34 36 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part36 : Checked 36 38 := certify 36 38 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part38 : Checked 38 40 := certify 38 40 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part40 : Checked 40 42 := certify 40 42 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part42 : Checked 42 44 := certify 42 44 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part44 : Checked 44 46 := certify 44 46 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part46 : Checked 46 48 := certify 46 48 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part48 : Checked 48 50 := certify 48 50 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part50 : Checked 50 52 := certify 50 52 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part52 : Checked 52 54 := certify 52 54 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part54 : Checked 54 56 := certify 54 56 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part56 : Checked 56 58 := certify 56 58 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part58 : Checked 58 60 := certify 58 60 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part60 : Checked 60 62 := certify 60 62 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part62 : Checked 62 64 := certify 62 64 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part64 : Checked 64 66 := certify 64 66 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part66 : Checked 66 68 := certify 66 68 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part68 : Checked 68 70 := certify 68 70 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part70 : Checked 70 72 := certify 70 72 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part72 : Checked 72 74 := certify 72 74 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part74 : Checked 74 76 := certify 74 76 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part76 : Checked 76 78 := certify 76 78 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part78 : Checked 78 80 := certify 78 80 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part80 : Checked 80 82 := certify 80 82 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part82 : Checked 82 84 := certify 82 84 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part84 : Checked 84 86 := certify 84 86 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part86 : Checked 86 88 := certify 86 88 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part88 : Checked 88 90 := certify 88 90 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part90 : Checked 90 92 := certify 90 92 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part92 : Checked 92 94 := certify 92 94 (by decide +kernel)

theorem allChecks : ((List.range 94).all fun x => (List.range 17).all fun k => check pp qq x k) = true := by
  have total : Checked 0 94 := (joinChecks (joinChecks (joinChecks (joinChecks (joinChecks part0 part2) (joinChecks part4 (joinChecks part6 part8))) (joinChecks (joinChecks part10 (joinChecks part12 part14)) (joinChecks part16 (joinChecks part18 part20)))) (joinChecks (joinChecks (joinChecks part22 (joinChecks part24 part26)) (joinChecks part28 (joinChecks part30 part32))) (joinChecks (joinChecks part34 (joinChecks part36 part38)) (joinChecks part40 (joinChecks part42 part44))))) (joinChecks (joinChecks (joinChecks (joinChecks part46 (joinChecks part48 part50)) (joinChecks part52 (joinChecks part54 part56))) (joinChecks (joinChecks part58 (joinChecks part60 part62)) (joinChecks part64 (joinChecks part66 part68)))) (joinChecks (joinChecks (joinChecks part70 (joinChecks part72 part74)) (joinChecks part76 (joinChecks part78 part80))) (joinChecks (joinChecks part82 (joinChecks part84 part86)) (joinChecks part88 (joinChecks part90 part92))))))
  exact List.all_eq_true.mpr fun x hx => total.spec x (Nat.zero_le _) (List.mem_range.mp hx)

lemma integral (x : ℕ) (b : ℤ)
    (hd : b^17 ∣ ∑ i ∈ range 17, b^i*fg x i) :
    b^17 ∣ D*value pp x b := by
  have sizes : ((List.range 17).all fun i =>
      decide ((co pp i).length ≤ 94) && decide ((co qq i).length ≤ 5*(i+1)+3)) = true := by
    decide +kernel
  simp only [List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq] at sizes
  have chk := allChecks
  simp only [List.all_eq_true,List.mem_range] at chk
  let u (i : ℕ) := newt x (co qq i)
  have e (k : ℕ) (hk : k < 17) : D*val x (co pp k) = conv u (fg x) k :=
    interp pp qq k hk (sizes k hk).1 (fun i hi => (sizes i (by omega)).2)
      (fun z hz => chk z hz k hk) x
  rw [value_eq, mul_sum]
  convert convolution 17 b u (fg x) hd using 1
  apply sum_congr rfl
  intro i hi
  rw [← e i (mem_range.mp hi)]
  ring

def cost (v : List ℤ) : ℕ := v.foldr (fun z s => z.natAbs+84001*1000^4*s) 0
def total (p : List (List ℤ)) : ℕ :=
  ((List.range 17).map (fun i => 1000^(5*i)*cost (co p i))).sum

lemma scaled (a x : ℕ) (ha : 1000 ≤ a) (hx : x ≤ 84001*a^4)
    (v : List ℤ) (n : ℕ) (hv : 4*(v.length-1) ≤ n) :
    1000^n*(val x v).natAbs ≤ a^n*cost v := by
  induction v generalizing n with
  | nil => simp [val,cost]
  | cons z u ih =>
    have t : 1000^n*z.natAbs ≤ a^n*z.natAbs := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ha _)
    cases u with
    | nil => simpa [val,cost] using t
    | cons w u =>
      simp only [List.length_cons] at hv
      have p := ih (n-4) (by simp only [List.length_cons]; omega)
      have e : 1000^n*x*(val x (w::u)).natAbs ≤ a^n*(84001*1000^4*cost (w::u)) := by
        calc
          _ ≤ 1000^n*(84001*a^4)*(val x (w::u)).natAbs := by gcongr
          _ = (84001*1000^4*a^4)*(1000^(n-4)*(val x (w::u)).natAbs) := by
            rw [show 1000^n = 1000^4*1000^(n-4) by rw [← pow_add, Nat.add_sub_of_le (by omega)]]
            ring
          _ ≤ (84001*1000^4*a^4)*(a^(n-4)*cost (w::u)) := Nat.mul_le_mul_left _ p
          _ = _ := by
            rw [show a^n = a^4*a^(n-4) by rw [← pow_add, Nat.add_sub_of_le (by omega)]]
            ring
      change 1000^n*(z+(x:ℤ)*val x (w::u)).natAbs ≤ a^n*(z.natAbs+84001*1000^4*cost (w::u))
      apply (Nat.mul_le_mul_left _ (Int.natAbs_add_le _ _)).trans
      rw [Int.natAbs_mul,Int.natAbs_natCast,mul_add,mul_add,← mul_assoc]
      exact Nat.add_le_add t e

lemma upper (a x : ℕ) (ha : 1000 ≤ a) (hx : x ≤ 84001*a^4)
    (p : List (List ℤ)) (hs : ∀ i < 17, 4*((co p i).length-1)+5*i ≤ 85)
    (hcost : 1331*total p < 1000^85) :
    1331*(value p x ((a:ℤ)^5)).natAbs < a^85 := by
  have e (i : ℕ) (hi : i ∈ range 17) :
      1000^85*((((a:ℤ)^5)^i*val x (co p i))).natAbs ≤ a^85*(1000^(5*i)*cost (co p i)) := by
    have u := hs i (mem_range.mp hi)
    have p' := scaled a x ha hx (co p i) (85-5*i) (by omega)
    rw [Int.natAbs_mul, Int.natAbs_pow,Int.natAbs_pow,Int.natAbs_natCast, ← pow_mul,
      show (1000:ℕ)^85 = 1000^(5*i)*1000^(85-5*i) by rw [← pow_add, Nat.add_sub_of_le (by omega)],
      show a^85 = a^(5*i)*a^(85-5*i) by rw [← pow_add, Nat.add_sub_of_le (by omega)]]
    linarith only [Nat.mul_le_mul_left (a^(5*i)*1000^(5*i)) p']
  have h := sum_le_sum e
  rw [← mul_sum,← mul_sum] at h
  have v : 1000^85*(value p x ((a:ℤ)^5)).natAbs ≤ a^85*total p := by
    rw [value_eq, total, sum_list]
    exact (Nat.mul_le_mul_left _ (Int.natAbs_sum_le _ _)).trans h
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (1000^85))
  linarith only [v,Nat.mul_lt_mul_of_pos_left hcost (by positivity : 0 < a^85)]

lemma parity (p : List (List ℤ)) (x a : ℤ) (ho : Odd a)
    (z : value p 0 1 % 2 = 1) (o : value p 1 1 % 2 = 1) :
    value p x (a^5) ≠ 0 := by
  have ex : x ≡ x%2 [ZMOD 2] := by simp [Int.ModEq]
  have ea : a^5 ≡ 1 [ZMOD 2] := by
    obtain ⟨t,ht⟩ := ho.pow (n:=5)
    change (a^5)%2 = 1%2
    omega
  have ev (u : List ℤ) : val x u ≡ val (x%2) u [ZMOD 2] := by
    induction u with
    | nil => rfl
    | cons b u ih =>
      change b+x*val x u ≡ b+x%2*val (x%2) u [ZMOD 2]
      exact (Int.ModEq.refl b).add (ex.mul ih)
  have eq (s : Finset ℕ) : (∑ i ∈ s, (a^5)^i*val x (co p i)) ≡
      (∑ i ∈ s, (1:ℤ)^i*val (x%2) (co p i)) [ZMOD 2] := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi,sum_insert hi]
      exact ((ea.pow i).mul (ev _)).add ih
  have e : value p x (a^5) % 2 = value p (x%2) 1 % 2 := by
    rw [value_eq,value_eq]; exact eq _
  intro h
  rw [h] at e
  rcases show x%2=0 ∨ x%2=1 by omega with h|h <;> rw [h] at e <;> omega


def row (a k : ℕ) := ∑ i ∈ range (k+1), (k.choose i*a^i)^5

lemma row_test (a r : ℕ) (ha : 0 < a) (hj : 17 ≤ r)
    (test : row a r ≡ row a (r+1) [MOD a^(5*(r+1))]) :
    ((a:ℤ)^5)^17 ∣ ∑ i ∈ range 17, ((a:ℤ)^5)^i*fg r i := by
  let j : ℕ := 17
  let l : ℕ := 5
  have hl : 0 < l := by decide
  change j ≤ r at hj
  change row a r ≡ row a (r+1) [MOD a^(l*(r+1))] at test
  let q := (a:ℤ)^l
  let f (i : ℕ) := q^i*fg r i
  have eq : (∑ i ∈ range (r+1+1), (((r+1).choose i:ℤ)*(a:ℤ)^i)^l) -
      (∑ i ∈ range (r+1), ((r.choose i:ℤ)*(a:ℤ)^i)^l) = q*∑ i ∈ range (r+1), f i := by
    have ex : (∑ i ∈ range (r+1), ((r.choose i:ℤ)*(a:ℤ)^i)^l) =
        ∑ i ∈ range (r+1+1), ((r.choose i:ℤ)*(a:ℤ)^i)^l := by
      rw [sum_range_succ _ (r+1)]; simp [zero_pow hl.ne']
    rw [ex,← sum_sub_distrib,sum_range_succ' _ (r+1),mul_sum]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_pow, sub_self, add_zero]
    refine sum_congr rfl fun i _ => ?_
    dsimp [f,fg,q,l]
    rw [pow_succ (a:ℤ) i]
    ring
  have hd := Nat.modEq_iff_dvd.mp test
  unfold row at hd
  change ((a^(l*(r+1)):ℕ):ℤ) ∣ ((∑ i ∈ range (r+1+1), ((r+1).choose i*a^i)^l:ℕ):ℤ) - ((∑ i ∈ range (r+1), (r.choose i*a^i)^l:ℕ):ℤ) at hd
  push_cast at hd
  rw [eq,pow_mul] at hd
  have hd' : q^(j+1) ∣ q*∑ i ∈ range (r+1), f i := (pow_dvd_pow q (by omega : j+1 ≤ r+1)).trans hd
  rw [pow_succ',mul_dvd_mul_iff_left (by dsimp [q]; positivity : q ≠ 0)] at hd'
  have endd : q^j ∣ ∑ i ∈ range (r+1-j), f (j+i) := by
    exact dvd_sum fun i _ => dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  rw [show r+1=j+(r+1-j) by omega,sum_range_add] at hd'
  exact (dvd_add_left endd).mp hd'

set_option maxRecDepth 8192 in
theorem power5 (a r : ℕ) (ha : 1000 ≤ a) (ho : Odd a) (hr : a ≤ r)
    (hu : r+1 < 128*(a+1)^4*5^4) :
    ¬ row a r ≡ row a (r+1) [MOD a^(5*(r+1))] := by
  intro test
  have h := integral r ((a:ℤ)^5) (row_test a r (by omega) (by omega) test)
  have dv := Int.natAbs_dvd_natAbs.mpr h
  rw [← pow_mul,Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_mul,
    show D.natAbs = 1331 by decide] at dv
  have hv : r ≤ 84001*a^4 := by
    have t := Nat.pow_le_pow_left (by omega : 100*(a+1) ≤ 101*a) 4
    linarith only [hu,t,show 0 ≤ a^4 by positivity]
  have hs : ((List.range 17).all fun i => decide (4*((co pp i).length-1)+5*i ≤ 85)) = true := by
    decide +kernel
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at hs
  have up := upper a r ha hv pp hs (by decide +kernel)
  have z := Nat.eq_zero_of_dvd_of_lt dv up
  have oh : Odd (a:ℤ) := by
    obtain ⟨u,hu⟩ := ho
    exact ⟨u,by exact_mod_cast hu⟩
  have ne := parity pp r a oh (by decide +kernel) (by decide +kernel)
  exact ne (Int.natAbs_eq_zero.mp (by omega))

end Power5

namespace Power6
open Finset Polynomial

def D : ℤ := 366316295872518216225
def val (x : ℤ) (u : List ℤ) := u.foldr (fun a s => a+x*s) 0
def co (p : List (List ℤ)) (i : ℕ) := (p[i]?).getD []
def fg (r i : ℕ) := ((r+1).choose (i+1):ℤ)^6 - (r.choose (i+1):ℤ)^6
def diff (r i : ℕ) :=
  let b (x : ℕ) := x.descFactorial (i+1)/(i+1).factorial
  (b (r+1):ℤ)^6 - (b r:ℤ)^6

lemma sum_list {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append,List.sum_append,ih,sum_range_succ]; simp


def scale : ℤ := 479821346868676869013360078722144429151205562777600000000000

def check (p q : List (List ℤ)) (x k : ℕ) :=
  (val x (co q k) % scale == 0) &&
  (scale * D * val x (co p k) ==
    ((List.range (k+1)).map (fun i => val x (co q i)*diff x (k-i))).sum)

lemma diff_eq (x i : ℕ) : diff x i = fg x i := by
  have e (x k : ℕ) : x.descFactorial k/k.factorial = x.choose k := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]
  simp only [diff,fg,e]

noncomputable def rep (u : List ℤ) : ℤ[X] :=
  u.foldr (fun a s => C a+X*s) 0

lemma eval_rep (x : ℤ) (u : List ℤ) : (rep u).eval (x:ℤ) = val x u := by
  induction u with
  | nil => simp [rep,val]
  | cons a u ih =>
    change eval x (C a+X*rep u) = a+x*val x u
    simp [ih]

lemma deg_rep (u : List ℤ) : (rep u).natDegree ≤ u.length-1 := by
  induction u with
  | nil => simp [rep]
  | cons a u ih =>
    cases u with
    | nil => simp [rep]
    | cons b u =>
      change (C a+X*rep (b::u)).natDegree ≤ (a::b::u).length-1
      apply (natDegree_add_le _ _).trans
      simp only [natDegree_C,List.length_cons]
      apply max_le (by omega)
      apply natDegree_mul_le.trans
      rw [natDegree_X]
      simp only [List.length_cons] at ih
      omega

noncomputable def fall (u : ℤ[X]) : ℕ → ℤ[X]
  | 0 => 1
  | k+1 => (u-C (k:ℤ))*fall u k

lemma eval_fall (x n k : ℕ) (u : ℤ[X]) (hu : u.eval (x:ℤ) = n) :
    (fall u k).eval (x:ℤ) = (n.descFactorial k:ℤ) := by
  induction k with
  | zero => simp [fall]
  | succ k ih =>
    rw [fall,eval_mul,eval_sub,hu,eval_C,ih,Nat.descFactorial_succ,Nat.cast_mul]
    by_cases t : k ≤ n
    · rw [Nat.cast_sub t]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
      simp

lemma deg_fall (u : ℤ[X]) (hu : u.natDegree ≤ 1) (k : ℕ) : (fall u k).natDegree ≤ k := by
  induction k with
  | zero => simp [fall]
  | succ k ih =>
    rw [fall]
    apply natDegree_mul_le.trans
    have p := natDegree_sub_le u (C (k:ℤ))
    rw [natDegree_C] at p
    omega

noncomputable def facP (i : ℕ) (u : ℤ[X]) :=
  C (((19).factorial/(i+1).factorial:ℕ) : ℤ)*fall u (i+1)
noncomputable def dg (i : ℕ) : ℤ[X] := (facP i (X+1))^6 - (facP i X)^6

lemma eval_facP (x n i : ℕ) (u : ℤ[X]) (hu : u.eval (x:ℤ) = n) (hi : i < 19) :
    (facP i u).eval (x:ℤ) = ((19).factorial:ℤ)*n.choose (i+1) := by
  rw [facP,eval_mul,eval_C,eval_fall x n _ u hu,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, ← mul_assoc, ← Nat.cast_mul,Nat.div_mul_cancel (Nat.factorial_dvd_factorial hi)]

lemma eval_dg (x i : ℕ) (hi : i < 19) :
    (dg i).eval (x:ℤ) = ((19).factorial:ℤ)^6*fg x i := by
  have xp : (X+1:ℤ[X]).eval (x:ℤ) = ((x+1:ℕ):ℤ) := by simp
  rw [dg,eval_sub,eval_pow,eval_pow,eval_facP _ _ _ _ xp hi,
    eval_facP x x i X eval_X hi,fg,mul_pow,mul_pow,mul_sub]

lemma deg_dg (i : ℕ) : (dg i).natDegree ≤ 6*(i+1) := by
  have est (u : ℤ[X]) (hu : u.natDegree ≤ 1) : ((facP i u)^6).natDegree ≤ 6*(i+1) := by
    apply natDegree_pow_le.trans
    exact Nat.mul_le_mul_left _ ((natDegree_C_mul_le _ _).trans (deg_fall u hu (i+1)))
  exact (natDegree_sub_le _ _).trans (max_le (est (X+1) (by apply (natDegree_add_le _ _).trans; simp)) (est X (by simp)))



/-- The first N values of a polynomial of degree < N determine all
congruences to zero at natural numbers, via the Newton expansion. -/
lemma extend_dvd (P : ℤ[X]) (N : ℕ) (c : ℤ) (hP : P.natDegree < N)
    (h : ∀ x : ℕ, x < N → c ∣ P.eval x) (x : ℕ) : c ∣ P.eval x := by
  have e := shift_eq_sum_fwdDiff_iter (1:ℤ) P.eval x 0
  rw [nsmul_eq_mul, mul_one, zero_add] at e
  rw [e]
  refine dvd_sum fun i _ => ?_
  rw [nsmul_eq_mul]
  apply dvd_mul_of_dvd_right
  by_cases hi : i < N
  · rw [fwdDiff_iter_eq_sum_shift]
    apply dvd_sum
    intro j hj
    rw [zsmul_eq_mul, nsmul_eq_mul, mul_one, zero_add]
    exact dvd_mul_of_dvd_right (h j (by have := mem_range.mp hj; omega)) _
  · rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (show P.natDegree < i by omega)]
    exact dvd_zero c

lemma interp (p q : List (List ℤ)) (k : ℕ) (hk : k < 19)
    (hp : (co p k).length ≤ 124)
    (hq : ∀ i ≤ k, (co q i).length ≤ 6*(i+1)+3)
    (h : ∀ x < 124, check p q x k = true) (r : ℕ) :
    scale*D*val r (co p k) = ∑ i ∈ range (k+1), val r (co q i)*fg r (k-i) := by
  let m := ((19).factorial:ℤ)^6
  let f := C (m*(scale*D))*rep (co p k)
  let g := ∑ i ∈ range (k+1), rep (co q i)*dg (k-i)
  have fdeg : f.natDegree ≤ 123 :=
    (natDegree_C_mul_le _ _).trans ((deg_rep _).trans (by omega))
  have gdeg : g.natDegree ≤ 123 := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    have ii : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
    exact natDegree_mul_le.trans (le_trans (Nat.add_le_add (deg_rep _) (deg_dg _))
      (by have := hq i ii; omega))
  have ef (x : ℕ) : f.eval (x:ℤ) = m*(scale*D*val x (co p k)) := by simp [f,eval_rep,mul_assoc]
  have eg (x : ℕ) : g.eval (x:ℤ) = m*∑ i ∈ range (k+1), val x (co q i)*fg x (k-i) := by
    rw [mul_sum]
    dsimp [g]
    rw [eval_finsetSum]
    refine sum_congr rfl fun i hi => ?_
    have ii : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [eval_mul,eval_rep,eval_dg _ _ (by omega)]
    dsimp [m]
    ring
  have e : f=g := by
    apply eq_of_degrees_lt_of_eval_index_eq (v:=fun i : ℕ => (i:ℤ)) (range 124)
      (by intro i _ j _ he; exact Int.ofNat_inj.mp he)
    · apply degree_le_natDegree.trans_lt
      rw [card_range]; exact_mod_cast (Nat.lt_succ_of_le fdeg)
    · apply degree_le_natDegree.trans_lt
      rw [card_range]; exact_mod_cast (Nat.lt_succ_of_le gdeg)
    · intro x hx
      rw [ef,eg]
      have ok := h x (mem_range.mp hx)
      congr 1
      simp only [check, Bool.and_eq_true, beq_iff_eq, sum_list, diff_eq] at ok
      exact ok.2
  apply mul_left_cancel₀ (by dsimp [m]; positivity : m ≠ 0)
  rw [← ef,← eg,e]

def conv (u f : ℕ → ℤ) (k : ℕ) := ∑ i ∈ range (k+1), u i*f (k-i)

lemma convolution (n : ℕ) (q : ℤ) (u f : ℕ → ℤ)
    (h : q^n ∣ ∑ i ∈ range n, q^i*f i) :
    q^n ∣ ∑ i ∈ range n, q^i*conv u f i := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    have h' : q^n ∣ ∑ i ∈ range n, q^i*f i := by
      have t := (pow_dvd_pow q (by omega : n ≤ n+1)).trans h
      rw [sum_range_succ] at t
      exact (dvd_add_left (dvd_mul_right _ _)).mp t
    let v := fun i => u (i+1)
    have split (i : ℕ) : conv u f (i+1) = conv v f i+u 0*f (i+1) := by
      simp only [conv,sum_range_succ' _ (i+1),Nat.add_sub_add_right,v,Nat.sub_zero]
    have eq : (∑ i ∈ range (n+1), q^i*conv u f i) =
        q*(∑ i ∈ range n, q^i*conv v f i) + u 0*(∑ i ∈ range (n+1), q^i*f i) := by
      rw [sum_range_succ' _ n, sum_range_succ' (fun i => q^i*f i) n, mul_add,
        mul_sum, mul_sum, ← add_assoc, ← sum_add_distrib]
      congr 1
      · refine sum_congr rfl fun i _ => ?_
        rw [split,pow_succ]; ring
      · simp [conv]
    rw [eq]
    refine dvd_add ?_ (dvd_mul_of_dvd_right h _)
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih v h')

def value (p : List (List ℤ)) (x b : ℤ) :=
  ((List.range 19).map fun i => b^i*val x (co p i)).sum

lemma value_eq (p : List (List ℤ)) (x b : ℤ) :
    value p x b = ∑ i ∈ range 19, b^i*val x (co p i) := sum_list _ _
def pp : List (List ℤ) := [
  [134945727645466851634980903645702972180162338459741399815324824248351988438835277070336000000000, 966613170805591139650974230826623489871493635769651216788280506655822172341734343704576000000000, 3063268779946501230518575408261368801079513168600252933539156406420372046017783085924352000000000, 5688564530138179818978672211938401892712160357557950576930307163197039927631198206033920000000000, 6978039551278975899020261315718676251098015075142053554305117090017196888018251937742848000000000, 6170742852491229513644470521315160871105492823046452622193023652498062079890228160495616000000000, 4180021095725612904955825705765444337638194647000792291065471004974812763000830311792640000000000, 2403810236734811943827588803264971006756743001229786358621882337488656254883224335941632000000000, 1151922259753158596589947903295546988105173247003683747388105323487904890407580575203328000000000, 382402538681629765183515011522527457759661895631905035309182389986134337244728026726400000000000, 37470933371510358254169483061805912563927526508898173405005448244663701072381204234240000000000],
  [-457964981372477437692634166582049864609278284415941107684011411686233571086154928121446400000000, -3211693850458600532207435390332071377748167968098260038675898476408603779834877130991206400000000, -10057999727720829358351186399592257489556478531810081611812386277569924493195953865909862400000000, -18839130854011981829856047675928152835724220461101797686375171189291672828875828915653836800000000, -24169518739488974523285913577448608596822878733417072812070847679818524622925267991737139200000000, -23379894701969919516330631987357879595339845929510021388374597651326179854357979634388172800000000, -17721153939890828968866058940120077414181068568833021598797821725366407664799261486848409600000000, -10886350973497053111473881705940690170612931321455520026563763833485890855325233238664806400000000, -4904319557001489556058232978133832553095614793571432196559091650980525406776304819660390400000000, -1288037487696723318677293813584471180729643093012783072804496932949644378500868298558668800000000, -30303462702810907516618975451494354567576930965730057609803168940343646968572876003737600000000],
  [634014709980810136378515584698773595393121302767005763213682465811788020836016859297873920000000, 4330286849796474848815198783313406083491893995361230540793067571853577098545475310835466240000000, 13281408109567289544023314809567003678628791082004650884353660349065116036935277674391142400000000, 24639823577137216383960244900398397316779987559071054181958476747922684354123022805049016320000000, 31755144087304505995120307548029298422115230260391978458812903676809206250055567772462612480000000, 30970325065521798186377099114522429768860059296525267863401330460187139534045229059240099840000000, 23044750853075287805849546509905269568408735472329516568394156324381903995086602731152998400000000, 13200903913102369901345554074750608931257546231466910257717318923459897008335335373385236480000000, 4956846745685531509641661250409763413330517522741266121082463782021833240831757961438167040000000, 745962898407637624564930941481046882816272863870899347975074690812360735496214708003799040000000, -200447045101731811690380961994599328873717377938165105083341711376182209927469961073131520000000],
  [-458036193726406518174991334864309808629712856077622394334140618000108928366528396372895334400000, -3012048427338948037846717918982489310153816960889740810633067538521871667603595610350524825600000, -8879199462324208716568207290421768991434243937797494117405964214259295607975700838390903603200000, -15808873589058521603277298563602877224602349564233984649260641866807646350692251735624253440000000, -19454368436086737790850662488453769603745125701795381962465787697204052149496714600852226048000000, -17833675102780625924114984767903465119588510122549935586889179452265520826294668044414641766400000, -11972081938225016750984474656059139582900698112532751250744775919376803067954879286824088371200000, -5963623268933663167079196068285972213885516977600362239300532840581593409283163868356411392000000, -1629655378323450640933498575851712687718921408774874807265960893145483616107015449547374592000000, 89755190474205134108670162294398245371844238515760203395428852930710091849478157142851584000000, 201550072218007888942735029685074578167824300682343704400355711390176106622635326941691904000000],
  [186156190379576441561994369201605459712397824581797898848811287337647823888497827145203056640000, 1167654565787996861639382224240149881097314396464568710974389510675903282611418242572167413760000, 3265714917950760758094611977334003327870537844945921609282290073888707445380929512442846248960000, 5490018006753675174965183014912377212912135405274660995628918547216910980337758326950170460160000, 6358663175401511989233400620229014592057173622338538214669340056892991787435929313840851845120000, 5504092537131053982964470495891509424441793054863119911433039332138110640042672808012831784960000, 3536501772577221862767620204579124854141766746267148392252100892983855191390150229350256476160000, 1894525447838095611445967560692704809608494158319709694763008987397709663336359716688111861760000, 699240506458941324978992236589531985283650999355755739553440946799002888501757649935988162560000, 142201052564126305904174502763291627097787416728801898315721935455033291431255806621358489600000, -393376190979924466154464228163837167641587292837414986497141435781126553600000],
  [-42837858722859655931319426825480931790079332222830578988913022720362814407850961807195324416000, -253709344370245976240436009696503562468362155318914392187708434433432879090632968101462657024000, -660804439442073032824519185968398344930850748991126719538294951405555417827211831314028410880000, -1009992695730226638707296241859633952956754099747239865331347526830494175434544501759834140672000, -1015143149085720181452806050914777090498734674810520052448998742429254800682940641344018214912000, -697308181121955009604400618091681014999022295804587338196522285824385309686923912559922026496000, -279475916666711557371263282182775202160118088187359303187592193821731843428943811898052380672000, -83953681780520758783986716969574454060784053637859686037394050277612742200228200611183775744000, -8603345808330159484957482635230717200571735296041879592442512212125178584186347849236877312000, 245504878270051266623795794420650499227761615047309830555996116308246861824000, -1413920163072752595265635291573482742866450294394287413248000],
  [5451514038051374367901058779044136938046673097063989007902630316471049440520950200864392262400, 30790774017647343763788989195395530772232410765405197588795921535774365300635295224015844934400, 76395866020765516565441051124073558913474995460259267657134048594356083848345174903020403020800, 111364560451353549397062631404527524770173652094954214876511145790163472698074016110913116505600, 106533136224373241300147749762086868694821635671079936406127885296493067721321818305771112633600, 68226039077559932995292903687297862464411258464563339712286527032446107018456347363792828268800, 22170704352961062475609459571089436494648682883056824221734050545432396123238156475284695168000, 4564312732478395709738985234129764096096251720816122033746471475412930038606791810969504908800, -28450306444057605468105547784396872119425299091942486056352596293594543801600, 313390708734755092300085290346333498242471974437919378912000, -1316589949414169256832746020014016213388800],
  [-345867529642885584106197455682957880626219364163764486872068137759218828186611269297832139600, -1852899813016210074496386683433600218150211962569720291031543785255287165774308703295140004128, -4350578753338576769491753219127661015034553702549258817907348557384555799459931871957001174416, -6026046661398533962380916171105828081552328505570730931936115933122741909750483341294907868384, -5510482817855687159912682385106667458074735002309712407954783248058884081625345856963852579056, -3328027216329149649774934999411305980192843156824605239764913802786477732222454736748575751936, -833040810377226889879176862671773463901897071883450356675850167186697671707127987903768960336, 4682909083758753022058617121356528450794501750192368764089791070242180457888, -8958694324278236401875484275593964610134726433371758508048, -76074190317659720487750823921658477759712, -713119401278773451076912],
  [8811606662485096826426090742202800270295557071456721220934312677757730797230976170413878899, 40447381001550419827150440633669716532688384204601681814263525556651223938143262359834346900, 77160252397709471124634129895758684335184322849690858941161601466109289683182375584195322353, 83758500612071882949730736321541107495114036313621069577186906094151779196247882291884460481, 60422470583010588921715404426929807041749374310568509626278995351921723479362978293508027065, 28339692683370548424978118237390554335441292801885700013179874234261550486379909061552035234, -37624090297615404826343473369519905614635822796077755808336882599409987732, -5039165846602242203540791917361133677122485717814530741613, 27446164492686729993000586594967681724055, -9540569072508399645749, 1047417],
  [-24514482380448076757931765212850612616717452300371844872287554891963744065062931528360562, -12484813491681709611486600540866269236301696005856231733712645827216097187079154902949331, 53100681040213857530338569618908946685117139569564649183678342444003055501488315041011601, -76717309385010202794345084967026013120039716895914605199284448963635841033765177725468970, -182285856657124276282928806450316529281977457697511919093284866981968493737272179222219699, 139058915987419702231424605942060990607351765543132349866790337128705535708, -1863330294196439395892430920507011751714793742867267680612, 1462109052393011312830762796958741083043, 30470217218239986060301, -237387],
  [128768022675949902658097149040406058882754155489503078156220853162742716357533176536282, 5679142206360144210462852993462440836918419815319751439485603091760114200391023126643954, 16005240109757358967807785601234314896525388990807926187935819856791240022973117661856472, 12143265572074707034110901254418671115070728690081951879851095334696844641157373810788129, 6948638685605255895555354007704768999406408113613725727330065143025980287, -166073565702971587238067176503952738692232400424615314945, -622336284900114999185790721417438185374, 2197892871907024989466, -14410],
  [-127334722194084308270222821519275642782907220881015564335146225326628980725101183413315, -288698001583949228430691736065106042676869636676143201495892199982702411071704791271098, -131958571235359051000564061170097068825126739684809537671967256500885567134623903473258, -2194006692925063743911954909322407964642040613359540008374675714107100701, 3398840297577434002530704061456964179832163821128091278, 107630357557194787312566041750698365435, -845425257833320314773, 1636],
  [-4017845212589456782322546442919572623559631869431562419197193686667845990129979780490, -6566160087660010929668568633491693903376337779367879038919065408766272617536369710432, -528997286943743461687465566125405186825317378073339817891865770446489507, -17774058447510403725849899927011572818362241651271541, -8585517366748880429743069759664804327, 18779380653853539158, -798],
  [-14701468869533475735141944693556906570104769208908015205829473613248641121436778449, 35609771555385823455773302918968420946515688193047935996684948376020239, 348123261366843772028796321996299359852429704039753845, -4565042714139918191128277977352728088, 23994162387579157414, -7],
  [20783205540407958365631054018715759797294846676763243342959238897787095, 29278579593878368711900287086151570700327411406503707, 595515401562916283748642918313695301, -5527060591977614161, 17],
  [97523940893410255207007183973105450595976269432886, 3651624980035311898860662368266934, -129980035924311533, -2],
  [-21349631045489647236036307048195812, -86926887553413384],
  [-26938138352982105],
  []]


/-- At each integer abscissa, generate candidate quotient values by
triangular division. Later checks verify them even if division truncates. -/
def w0 (x : ℕ) : ℤ := (D*val x (co pp 0)) / diff x 0
def w1 (x : ℕ) : ℤ := (D*val x (co pp 1) - w0 x*diff x 1) / diff x 0
def w2 (x : ℕ) : ℤ := (D*val x (co pp 2) - w0 x*diff x 2 - w1 x*diff x 1) / diff x 0
def w3 (x : ℕ) : ℤ := (D*val x (co pp 3) - w0 x*diff x 3 - w1 x*diff x 2 - w2 x*diff x 1) / diff x 0
def w4 (x : ℕ) : ℤ := (D*val x (co pp 4) - w0 x*diff x 4 - w1 x*diff x 3 - w2 x*diff x 2 - w3 x*diff x 1) / diff x 0
def w5 (x : ℕ) : ℤ := (D*val x (co pp 5) - w0 x*diff x 5 - w1 x*diff x 4 - w2 x*diff x 3 - w3 x*diff x 2 - w4 x*diff x 1) / diff x 0
def w6 (x : ℕ) : ℤ := (D*val x (co pp 6) - w0 x*diff x 6 - w1 x*diff x 5 - w2 x*diff x 4 - w3 x*diff x 3 - w4 x*diff x 2 - w5 x*diff x 1) / diff x 0
def w7 (x : ℕ) : ℤ := (D*val x (co pp 7) - w0 x*diff x 7 - w1 x*diff x 6 - w2 x*diff x 5 - w3 x*diff x 4 - w4 x*diff x 3 - w5 x*diff x 2 - w6 x*diff x 1) / diff x 0
def w8 (x : ℕ) : ℤ := (D*val x (co pp 8) - w0 x*diff x 8 - w1 x*diff x 7 - w2 x*diff x 6 - w3 x*diff x 5 - w4 x*diff x 4 - w5 x*diff x 3 - w6 x*diff x 2 - w7 x*diff x 1) / diff x 0
def w9 (x : ℕ) : ℤ := (D*val x (co pp 9) - w0 x*diff x 9 - w1 x*diff x 8 - w2 x*diff x 7 - w3 x*diff x 6 - w4 x*diff x 5 - w5 x*diff x 4 - w6 x*diff x 3 - w7 x*diff x 2 - w8 x*diff x 1) / diff x 0
def w10 (x : ℕ) : ℤ := (D*val x (co pp 10) - w0 x*diff x 10 - w1 x*diff x 9 - w2 x*diff x 8 - w3 x*diff x 7 - w4 x*diff x 6 - w5 x*diff x 5 - w6 x*diff x 4 - w7 x*diff x 3 - w8 x*diff x 2 - w9 x*diff x 1) / diff x 0
def w11 (x : ℕ) : ℤ := (D*val x (co pp 11) - w0 x*diff x 11 - w1 x*diff x 10 - w2 x*diff x 9 - w3 x*diff x 8 - w4 x*diff x 7 - w5 x*diff x 6 - w6 x*diff x 5 - w7 x*diff x 4 - w8 x*diff x 3 - w9 x*diff x 2 - w10 x*diff x 1) / diff x 0
def w12 (x : ℕ) : ℤ := (D*val x (co pp 12) - w0 x*diff x 12 - w1 x*diff x 11 - w2 x*diff x 10 - w3 x*diff x 9 - w4 x*diff x 8 - w5 x*diff x 7 - w6 x*diff x 6 - w7 x*diff x 5 - w8 x*diff x 4 - w9 x*diff x 3 - w10 x*diff x 2 - w11 x*diff x 1) / diff x 0
def w13 (x : ℕ) : ℤ := (D*val x (co pp 13) - w0 x*diff x 13 - w1 x*diff x 12 - w2 x*diff x 11 - w3 x*diff x 10 - w4 x*diff x 9 - w5 x*diff x 8 - w6 x*diff x 7 - w7 x*diff x 6 - w8 x*diff x 5 - w9 x*diff x 4 - w10 x*diff x 3 - w11 x*diff x 2 - w12 x*diff x 1) / diff x 0
def w14 (x : ℕ) : ℤ := (D*val x (co pp 14) - w0 x*diff x 14 - w1 x*diff x 13 - w2 x*diff x 12 - w3 x*diff x 11 - w4 x*diff x 10 - w5 x*diff x 9 - w6 x*diff x 8 - w7 x*diff x 7 - w8 x*diff x 6 - w9 x*diff x 5 - w10 x*diff x 4 - w11 x*diff x 3 - w12 x*diff x 2 - w13 x*diff x 1) / diff x 0
def w15 (x : ℕ) : ℤ := (D*val x (co pp 15) - w0 x*diff x 15 - w1 x*diff x 14 - w2 x*diff x 13 - w3 x*diff x 12 - w4 x*diff x 11 - w5 x*diff x 10 - w6 x*diff x 9 - w7 x*diff x 8 - w8 x*diff x 7 - w9 x*diff x 6 - w10 x*diff x 5 - w11 x*diff x 4 - w12 x*diff x 3 - w13 x*diff x 2 - w14 x*diff x 1) / diff x 0
def w16 (x : ℕ) : ℤ := (D*val x (co pp 16) - w0 x*diff x 16 - w1 x*diff x 15 - w2 x*diff x 14 - w3 x*diff x 13 - w4 x*diff x 12 - w5 x*diff x 11 - w6 x*diff x 10 - w7 x*diff x 9 - w8 x*diff x 8 - w9 x*diff x 7 - w10 x*diff x 6 - w11 x*diff x 5 - w12 x*diff x 4 - w13 x*diff x 3 - w14 x*diff x 2 - w15 x*diff x 1) / diff x 0
def w17 (x : ℕ) : ℤ := (D*val x (co pp 17) - w0 x*diff x 17 - w1 x*diff x 16 - w2 x*diff x 15 - w3 x*diff x 14 - w4 x*diff x 13 - w5 x*diff x 12 - w6 x*diff x 11 - w7 x*diff x 10 - w8 x*diff x 9 - w9 x*diff x 8 - w10 x*diff x 7 - w11 x*diff x 6 - w12 x*diff x 5 - w13 x*diff x 4 - w14 x*diff x 3 - w15 x*diff x 2 - w16 x*diff x 1) / diff x 0
def w18 (x : ℕ) : ℤ := (D*val x (co pp 18) - w0 x*diff x 18 - w1 x*diff x 17 - w2 x*diff x 16 - w3 x*diff x 15 - w4 x*diff x 14 - w5 x*diff x 13 - w6 x*diff x 12 - w7 x*diff x 11 - w8 x*diff x 10 - w9 x*diff x 9 - w10 x*diff x 8 - w11 x*diff x 7 - w12 x*diff x 6 - w13 x*diff x 5 - w14 x*diff x 4 - w15 x*diff x 3 - w16 x*diff x 2 - w17 x*diff x 1) / diff x 0

def w (x k : ℕ) : ℤ := ([w0 x, w1 x, w2 x, w3 x, w4 x, w5 x, w6 x, w7 x, w8 x, w9 x, w10 x, w11 x, w12 x, w13 x, w14 x, w15 x, w16 x, w17 x, w18 x][k]?).getD 0

/-- Recover small signed coefficients from a single large-base value.
Both the polynomial identity and integer-valuedness are then certified
independently. No correctness of the reconstruction is assumed. -/
def base : ℕ := 2410312426921032588580116606028314112912093247945688951359675039065257391591803200669085024107346049663448766280888004787862416978794958324969612987890774651455213339381625224770782077917681499676845543137387820057597345857904599109461387122099507964997815641342300677629473355281617428411794163967785870370368969109221591943054232011562758450080579587850900993714892283476646631181515063804873375182260506246992837898705971012525843324401232986857004760339316736
def unpack : ℕ → ℤ → List ℤ
  | 0, _ => []
  | n+1, z =>
    let y := (z+↑(base/2)) / (base:ℤ)
    (z-y*base) :: unpack n y

def raw (i : ℕ) := scale * w base i

def qq : List (List ℤ) := (List.range 19).map fun i =>
  unpack (6*(i+1)) (raw i)

def bound (u : List ℤ) : ℕ := u.foldr (fun a s => a.natAbs+124*s) 0
def safe (i : ℕ) : Bool :=
  (val base (co qq i) == raw i) && (decide (bound (co qq i) < base/4))

def readVal (x i : ℕ) : ℤ :=
  (raw i + (base:ℤ)/2) % ((base:ℤ) - x) - (base:ℤ)/2

def fastCheck (x k : ℕ) :=
  (readVal x k % scale == 0) &&
  (scale * D * val x (co pp k) ==
    ((List.range (k+1)).map (fun i => readVal x i * diff x (k-i))).sum)
lemma eval_bound (x : ℕ) (hx : x < 124) (u : List ℤ) :
    (val x u).natAbs ≤ bound u := by
  induction u with
  | nil => simp [val,bound]
  | cons a u ih =>
    change (a + x*val x u).natAbs ≤ a.natAbs + 124*bound u
    apply (Int.natAbs_add_le _ _).trans
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.add_le_add_left (Nat.mul_le_mul hx.le ih) _

lemma eval_congr (x : ℕ) (u : List ℤ) :
    val base u ≡ val x u [ZMOD ((base:ℤ) - x)] := by
  induction u with
  | nil => exact Int.ModEq.refl _
  | cons a u ih =>
    have h : (x:ℤ) ≡ (base:ℤ) [ZMOD ((base:ℤ) - x)] :=
      Int.modEq_iff_dvd.mpr (dvd_refl _)
    exact Int.ModEq.add_left a (h.symm.mul ih)

/-- Evaluate a polynomial at x by reducing its value at the large base
modulo base − x. The verified bound makes the signed representative unique. -/
lemma read_eq (x i : ℕ) (hx : x < 124) (hs : safe i = true) :
    readVal x i = val x (co qq i) := by
  simp only [safe, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
  have hv := (eval_bound x hx (co qq i)).trans_lt hs.2
  have h := Int.ModEq.add_right ((base:ℤ)/2) (eval_congr x (co qq i))
  have hb : 4*124 < base := by decide
  rw [hs.1] at h
  unfold readVal
  change (_ : ℤ) % _ = _ % _ at h
  rw [h, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

lemma read_check (x k : ℕ) (hx : x < 124) (hk : k < 19)
    (hs : ∀ i < 19, safe i = true) (h : fastCheck x k = true) :
    check pp qq x k = true := by
  simp only [check, fastCheck, Bool.and_eq_true, beq_iff_eq, sum_list] at h ⊢
  refine ⟨by rw [← read_eq x k hx (hs _ hk)]; exact h.1, h.2.trans ?_⟩
  refine sum_congr rfl fun i hi => ?_
  have he := mem_range.mp hi
  rw [read_eq x i hx (hs i (by omega))]


/-- A certificate for a half-open interval of quotient polynomials.
The interval is split into small blocks to bound kernel memory. -/
structure SafeSpan (lo hi : ℕ) : Type where
  spec : ∀ x, lo ≤ x → x < hi → safe x = true

def certifyBound (lo hi : ℕ)
    (h : ((List.range (hi-lo)).all fun j =>
      safe (j+lo)) = true) :
    SafeSpan lo hi := by
  constructor
  intro x hl hu
  have e := List.all_eq_true.mp h (x-lo) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hl] at e
  exact e

def joinBounds {u v w : ℕ} (a : SafeSpan u v) (b : SafeSpan v w) : SafeSpan u w := by
  constructor
  intro x lo hi
  rcases lt_or_ge x v with e|e
  · exact a.spec x lo e
  · exact b.spec x e hi

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def boundPart0 : SafeSpan 0 3 := certifyBound 0 3 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def boundPart3 : SafeSpan 3 6 := certifyBound 3 6 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def boundPart6 : SafeSpan 6 9 := certifyBound 6 9 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def boundPart9 : SafeSpan 9 12 := certifyBound 9 12 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def boundPart12 : SafeSpan 12 15 := certifyBound 12 15 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def boundPart15 : SafeSpan 15 18 := certifyBound 15 18 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def boundPart18 : SafeSpan 18 19 := certifyBound 18 19 (by decide +kernel)

lemma allSafe : ∀ i < 19, safe i = true := by
  have total : SafeSpan 0 19 := (joinBounds (joinBounds boundPart0 (joinBounds boundPart3 boundPart6)) (joinBounds (joinBounds boundPart9 boundPart12) (joinBounds boundPart15 boundPart18)))
  exact fun i hi => total.spec i (Nat.zero_le _) hi


/-- A certificate for a half-open interval of interpolation points.
The interval is split into small blocks to bound kernel memory. -/
structure Checked (lo hi : ℕ) : Type where
  spec : ∀ x, lo ≤ x → x < hi → ((List.range 19).all fun k => fastCheck x k) = true

def certify (lo hi : ℕ)
    (h : ((List.range (hi-lo)).all fun j =>
      (List.range 19).all fun k => fastCheck (j+lo) k) = true) :
    Checked lo hi := by
  constructor
  intro x hl hu
  have e := List.all_eq_true.mp h (x-lo) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hl] at e
  exact e

def joinChecks {u v w : ℕ} (a : Checked u v) (b : Checked v w) : Checked u w := by
  constructor
  intro x lo hi
  rcases lt_or_ge x v with e|e
  · exact a.spec x lo e
  · exact b.spec x e hi

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part0 : Checked 0 4 := certify 0 4 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part4 : Checked 4 8 := certify 4 8 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part8 : Checked 8 12 := certify 8 12 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part12 : Checked 12 16 := certify 12 16 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part16 : Checked 16 20 := certify 16 20 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part20 : Checked 20 24 := certify 20 24 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part24 : Checked 24 28 := certify 24 28 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part28 : Checked 28 32 := certify 28 32 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part32 : Checked 32 36 := certify 32 36 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part36 : Checked 36 40 := certify 36 40 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part40 : Checked 40 44 := certify 40 44 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part44 : Checked 44 48 := certify 44 48 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part48 : Checked 48 52 := certify 48 52 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part52 : Checked 52 56 := certify 52 56 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part56 : Checked 56 60 := certify 56 60 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part60 : Checked 60 64 := certify 60 64 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part64 : Checked 64 68 := certify 64 68 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part68 : Checked 68 72 := certify 68 72 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part72 : Checked 72 76 := certify 72 76 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part76 : Checked 76 80 := certify 76 80 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part80 : Checked 80 84 := certify 80 84 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part84 : Checked 84 88 := certify 84 88 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part88 : Checked 88 92 := certify 88 92 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part92 : Checked 92 96 := certify 92 96 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part96 : Checked 96 100 := certify 96 100 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part100 : Checked 100 104 := certify 100 104 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part104 : Checked 104 108 := certify 104 108 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part108 : Checked 108 112 := certify 108 112 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part112 : Checked 112 116 := certify 112 116 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part116 : Checked 116 120 := certify 116 120 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part120 : Checked 120 124 := certify 120 124 (by decide +kernel)

theorem allChecks : ((List.range 124).all fun x => (List.range 19).all fun k => fastCheck x k) = true := by
  have total : Checked 0 124 := (joinChecks (joinChecks (joinChecks (joinChecks part0 (joinChecks part4 part8)) (joinChecks (joinChecks part12 part16) (joinChecks part20 part24))) (joinChecks (joinChecks (joinChecks part28 part32) (joinChecks part36 part40)) (joinChecks (joinChecks part44 part48) (joinChecks part52 part56)))) (joinChecks (joinChecks (joinChecks (joinChecks part60 part64) (joinChecks part68 part72)) (joinChecks (joinChecks part76 part80) (joinChecks part84 part88))) (joinChecks (joinChecks (joinChecks part92 part96) (joinChecks part100 part104)) (joinChecks (joinChecks part108 part112) (joinChecks part116 part120)))))
  exact List.all_eq_true.mpr fun x hx => total.spec x (Nat.zero_le _) (List.mem_range.mp hx)

lemma integral (x : ℕ) (b : ℤ)
    (hd : b^19 ∣ ∑ i ∈ range 19, b^i*fg x i) :
    b^19 ∣ D*value pp x b := by
  have sizes : ((List.range 19).all fun i =>
      decide ((co pp i).length ≤ 124) && decide ((co qq i).length ≤ 6*(i+1)+3)) = true := by
    decide +kernel
  simp only [List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq] at sizes
  have chk := allChecks
  simp only [List.all_eq_true,List.mem_range] at chk
  have divs (i : ℕ) (hi : i < 19) : scale ∣ val x (co qq i) := by
    rw [← eval_rep]
    apply extend_dvd _ 124
    · have e := (sizes i hi).2
      exact (deg_rep _).trans_lt (by omega)
    · intro y hy
      have ok := read_check y i hy hi allSafe (chk y hy i hi)
      simp only [check, Bool.and_eq_true, beq_iff_eq] at ok
      rw [eval_rep]
      exact Int.dvd_of_emod_eq_zero ok.1
  let u (i : ℕ) := val x (co qq i) / scale
  have e (k : ℕ) (hk : k < 19) : D*val x (co pp k) = conv u (fg x) k := by
    apply mul_left_cancel₀ (by decide : scale ≠ 0)
    rw [← mul_assoc, interp pp qq k hk (sizes k hk).1 (fun i hi => (sizes i (by omega)).2)
      (fun z hz => read_check z k hz hk allSafe (chk z hz k hk)) x, conv, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have ii : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
    dsimp [u]
    rw [← mul_assoc, Int.mul_ediv_cancel' (divs i (by omega))]
  rw [value_eq, mul_sum]
  convert convolution 19 b u (fg x) hd using 1
  apply sum_congr rfl
  intro i hi
  rw [← e i (mem_range.mp hi)]
  ring

def cost (v : List ℤ) : ℕ := v.foldr (fun z s => z.natAbs+174183*1350^4*s) 0
def total (p : List (List ℤ)) : ℕ :=
  ((List.range 19).map (fun i => 1350^(6*i)*cost (co p i))).sum

lemma scaled (a x : ℕ) (ha : 1350 ≤ a) (hx : x ≤ 174183*a^4)
    (v : List ℤ) (n : ℕ) (hv : 4*(v.length-1) ≤ n) :
    1350^n*(val x v).natAbs ≤ a^n*cost v := by
  induction v generalizing n with
  | nil => simp [val,cost]
  | cons z u ih =>
    have t : 1350^n*z.natAbs ≤ a^n*z.natAbs := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ha _)
    cases u with
    | nil => simpa [val,cost] using t
    | cons w u =>
      simp only [List.length_cons] at hv
      have p := ih (n-4) (by simp only [List.length_cons]; omega)
      have e : 1350^n*x*(val x (w::u)).natAbs ≤ a^n*(174183*1350^4*cost (w::u)) := by
        calc
          _ ≤ 1350^n*(174183*a^4)*(val x (w::u)).natAbs := by gcongr
          _ = (174183*1350^4*a^4)*(1350^(n-4)*(val x (w::u)).natAbs) := by
            rw [show 1350^n = 1350^4*1350^(n-4) by rw [← pow_add, Nat.add_sub_of_le (by omega)]]
            ring
          _ ≤ (174183*1350^4*a^4)*(a^(n-4)*cost (w::u)) := Nat.mul_le_mul_left _ p
          _ = _ := by
            rw [show a^n = a^4*a^(n-4) by rw [← pow_add, Nat.add_sub_of_le (by omega)]]
            ring
      change 1350^n*(z+(x:ℤ)*val x (w::u)).natAbs ≤ a^n*(z.natAbs+174183*1350^4*cost (w::u))
      apply (Nat.mul_le_mul_left _ (Int.natAbs_add_le _ _)).trans
      rw [Int.natAbs_mul,Int.natAbs_natCast,mul_add,mul_add,← mul_assoc]
      exact Nat.add_le_add t e

lemma upper (a x : ℕ) (ha : 1350 ≤ a) (hx : x ≤ 174183*a^4)
    (p : List (List ℤ)) (hs : ∀ i < 19, 4*((co p i).length-1)+6*i ≤ 114)
    (hcost : 366316295872518216225*total p < 1350^114) :
    366316295872518216225*(value p x ((a:ℤ)^6)).natAbs < a^114 := by
  have e (i : ℕ) (hi : i ∈ range 19) :
      1350^114*((((a:ℤ)^6)^i*val x (co p i))).natAbs ≤ a^114*(1350^(6*i)*cost (co p i)) := by
    have u := hs i (mem_range.mp hi)
    have p' := scaled a x ha hx (co p i) (114-6*i) (by omega)
    rw [Int.natAbs_mul, Int.natAbs_pow,Int.natAbs_pow,Int.natAbs_natCast, ← pow_mul,
      show (1350:ℕ)^114 = 1350^(6*i)*1350^(114-6*i) by rw [← pow_add, Nat.add_sub_of_le (by omega)],
      show a^114 = a^(6*i)*a^(114-6*i) by rw [← pow_add, Nat.add_sub_of_le (by omega)]]
    linarith only [Nat.mul_le_mul_left (a^(6*i)*1350^(6*i)) p']
  have h := sum_le_sum e
  rw [← mul_sum,← mul_sum] at h
  have v : 1350^114*(value p x ((a:ℤ)^6)).natAbs ≤ a^114*total p := by
    rw [value_eq, total, sum_list]
    exact (Nat.mul_le_mul_left _ (Int.natAbs_sum_le _ _)).trans h
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (1350^114))
  linarith only [v,Nat.mul_lt_mul_of_pos_left hcost (by positivity : 0 < a^114)]

lemma parity (p : List (List ℤ)) (x a : ℤ) (ho : Odd a)
    (z : value p 0 1 % 2 = 1) (o : value p 1 1 % 2 = 1) :
    value p x (a^6) ≠ 0 := by
  have ex : x ≡ x%2 [ZMOD 2] := by simp [Int.ModEq]
  have ea : a^6 ≡ 1 [ZMOD 2] := by
    obtain ⟨t,ht⟩ := ho.pow (n:=6)
    change (a^6)%2 = 1%2
    omega
  have ev (u : List ℤ) : val x u ≡ val (x%2) u [ZMOD 2] := by
    induction u with
    | nil => rfl
    | cons b u ih =>
      change b+x*val x u ≡ b+x%2*val (x%2) u [ZMOD 2]
      exact (Int.ModEq.refl b).add (ex.mul ih)
  have eq (s : Finset ℕ) : (∑ i ∈ s, (a^6)^i*val x (co p i)) ≡
      (∑ i ∈ s, (1:ℤ)^i*val (x%2) (co p i)) [ZMOD 2] := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi,sum_insert hi]
      exact ((ea.pow i).mul (ev _)).add ih
  have e : value p x (a^6) % 2 = value p (x%2) 1 % 2 := by
    rw [value_eq,value_eq]; exact eq _
  intro h
  rw [h] at e
  rcases show x%2=0 ∨ x%2=1 by omega with h|h <;> rw [h] at e <;> omega


def row (a k : ℕ) := ∑ i ∈ range (k+1), (k.choose i*a^i)^6

lemma row_test (a r : ℕ) (ha : 0 < a) (hj : 19 ≤ r)
    (test : row a r ≡ row a (r+1) [MOD a^(6*(r+1))]) :
    ((a:ℤ)^6)^19 ∣ ∑ i ∈ range 19, ((a:ℤ)^6)^i*fg r i := by
  let j : ℕ := 19
  let l : ℕ := 6
  have hl : 0 < l := by decide
  change j ≤ r at hj
  change row a r ≡ row a (r+1) [MOD a^(l*(r+1))] at test
  let q := (a:ℤ)^l
  let f (i : ℕ) := q^i*fg r i
  have eq : (∑ i ∈ range (r+1+1), (((r+1).choose i:ℤ)*(a:ℤ)^i)^l) -
      (∑ i ∈ range (r+1), ((r.choose i:ℤ)*(a:ℤ)^i)^l) = q*∑ i ∈ range (r+1), f i := by
    have ex : (∑ i ∈ range (r+1), ((r.choose i:ℤ)*(a:ℤ)^i)^l) =
        ∑ i ∈ range (r+1+1), ((r.choose i:ℤ)*(a:ℤ)^i)^l := by
      rw [sum_range_succ _ (r+1)]; simp [zero_pow hl.ne']
    rw [ex,← sum_sub_distrib,sum_range_succ' _ (r+1),mul_sum]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_pow, sub_self, add_zero]
    refine sum_congr rfl fun i _ => ?_
    dsimp [f,fg,q,l]
    rw [pow_succ (a:ℤ) i]
    ring
  have hd := Nat.modEq_iff_dvd.mp test
  unfold row at hd
  change ((a^(l*(r+1)):ℕ):ℤ) ∣ ((∑ i ∈ range (r+1+1), ((r+1).choose i*a^i)^l:ℕ):ℤ) - ((∑ i ∈ range (r+1), (r.choose i*a^i)^l:ℕ):ℤ) at hd
  push_cast at hd
  rw [eq,pow_mul] at hd
  have hd' : q^(j+1) ∣ q*∑ i ∈ range (r+1), f i := (pow_dvd_pow q (by omega : j+1 ≤ r+1)).trans hd
  rw [pow_succ',mul_dvd_mul_iff_left (by dsimp [q]; positivity : q ≠ 0)] at hd'
  have endd : q^j ∣ ∑ i ∈ range (r+1-j), f (j+i) := by
    exact dvd_sum fun i _ => dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  rw [show r+1=j+(r+1-j) by omega,sum_range_add] at hd'
  exact (dvd_add_left endd).mp hd'

set_option maxRecDepth 8192 in
theorem power6 (a r : ℕ) (ha : 1350 ≤ a) (ho : Odd a) (hr : a ≤ r)
    (hu : r+1 < 128*(a+1)^4*6^4) :
    ¬ row a r ≡ row a (r+1) [MOD a^(6*(r+1))] := by
  intro test
  have h := integral r ((a:ℤ)^6) (row_test a r (by omega) (by omega) test)
  have dv := Int.natAbs_dvd_natAbs.mpr h
  rw [← pow_mul,Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_mul,
    show D.natAbs = 366316295872518216225 by decide] at dv
  have hv : r ≤ 174183*a^4 := by
    have t := Nat.pow_le_pow_left (by omega : 100*(a+1) ≤ 101*a) 4
    linarith only [hu,t,show 0 ≤ a^4 by positivity]
  have hs : ((List.range 19).all fun i => decide (4*((co pp i).length-1)+6*i ≤ 114)) = true := by
    decide +kernel
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at hs
  have up := upper a r ha hv pp hs (by decide +kernel)
  have z := Nat.eq_zero_of_dvd_of_lt dv up
  have oh : Odd (a:ℤ) := by
    obtain ⟨u,hu⟩ := ho
    exact ⟨u,by exact_mod_cast hu⟩
  have ne := parity pp r a oh (by decide +kernel) (by decide +kernel)
  exact ne (Int.natAbs_eq_zero.mp (by omega))

end Power6

namespace Power7
open Finset Polynomial

def D : ℤ := 1
def val (x : ℤ) (u : List ℤ) := u.foldr (fun a s => a+x*s) 0
def co (p : List (List ℤ)) (i : ℕ) := (p[i]?).getD []
def fg (r i : ℕ) := ((r+1).choose (i+1):ℤ)^7 - (r.choose (i+1):ℤ)^7
def diff (r i : ℕ) :=
  let b (x : ℕ) := x.descFactorial (i+1)/(i+1).factorial
  (b (r+1):ℤ)^7 - (b r:ℤ)^7

lemma sum_list {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append,List.sum_append,ih,sum_range_succ]; simp


def scale : ℤ := 5140879470532574108643900025503634449084120933461019785775300540074670933966392515362816000000000000000000

def check (p q : List (List ℤ)) (x k : ℕ) :=
  (val x (co q k) % scale == 0) &&
  (scale * D * val x (co p k) ==
    ((List.range (k+1)).map (fun i => val x (co q i)*diff x (k-i))).sum)

lemma diff_eq (x i : ℕ) : diff x i = fg x i := by
  have e (x k : ℕ) : x.descFactorial k/k.factorial = x.choose k := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]
  simp only [diff,fg,e]

noncomputable def rep (u : List ℤ) : ℤ[X] :=
  u.foldr (fun a s => C a+X*s) 0

lemma eval_rep (x : ℤ) (u : List ℤ) : (rep u).eval (x:ℤ) = val x u := by
  induction u with
  | nil => simp [rep,val]
  | cons a u ih =>
    change eval x (C a+X*rep u) = a+x*val x u
    simp [ih]

lemma deg_rep (u : List ℤ) : (rep u).natDegree ≤ u.length-1 := by
  induction u with
  | nil => simp [rep]
  | cons a u ih =>
    cases u with
    | nil => simp [rep]
    | cons b u =>
      change (C a+X*rep (b::u)).natDegree ≤ (a::b::u).length-1
      apply (natDegree_add_le _ _).trans
      simp only [natDegree_C,List.length_cons]
      apply max_le (by omega)
      apply natDegree_mul_le.trans
      rw [natDegree_X]
      simp only [List.length_cons] at ih
      omega

noncomputable def fall (u : ℤ[X]) : ℕ → ℤ[X]
  | 0 => 1
  | k+1 => (u-C (k:ℤ))*fall u k

lemma eval_fall (x n k : ℕ) (u : ℤ[X]) (hu : u.eval (x:ℤ) = n) :
    (fall u k).eval (x:ℤ) = (n.descFactorial k:ℤ) := by
  induction k with
  | zero => simp [fall]
  | succ k ih =>
    rw [fall,eval_mul,eval_sub,hu,eval_C,ih,Nat.descFactorial_succ,Nat.cast_mul]
    by_cases t : k ≤ n
    · rw [Nat.cast_sub t]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
      simp

lemma deg_fall (u : ℤ[X]) (hu : u.natDegree ≤ 1) (k : ℕ) : (fall u k).natDegree ≤ k := by
  induction k with
  | zero => simp [fall]
  | succ k ih =>
    rw [fall]
    apply natDegree_mul_le.trans
    have p := natDegree_sub_le u (C (k:ℤ))
    rw [natDegree_C] at p
    omega

noncomputable def facP (i : ℕ) (u : ℤ[X]) :=
  C (((23).factorial/(i+1).factorial:ℕ) : ℤ)*fall u (i+1)
noncomputable def dg (i : ℕ) : ℤ[X] := (facP i (X+1))^7 - (facP i X)^7

lemma eval_facP (x n i : ℕ) (u : ℤ[X]) (hu : u.eval (x:ℤ) = n) (hi : i < 23) :
    (facP i u).eval (x:ℤ) = ((23).factorial:ℤ)*n.choose (i+1) := by
  rw [facP,eval_mul,eval_C,eval_fall x n _ u hu,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, ← mul_assoc, ← Nat.cast_mul,Nat.div_mul_cancel (Nat.factorial_dvd_factorial hi)]

lemma eval_dg (x i : ℕ) (hi : i < 23) :
    (dg i).eval (x:ℤ) = ((23).factorial:ℤ)^7*fg x i := by
  have xp : (X+1:ℤ[X]).eval (x:ℤ) = ((x+1:ℕ):ℤ) := by simp
  rw [dg,eval_sub,eval_pow,eval_pow,eval_facP _ _ _ _ xp hi,
    eval_facP x x i X eval_X hi,fg,mul_pow,mul_pow,mul_sub]

lemma deg_dg (i : ℕ) : (dg i).natDegree ≤ 7*(i+1) := by
  have est (u : ℤ[X]) (hu : u.natDegree ≤ 1) : ((facP i u)^7).natDegree ≤ 7*(i+1) := by
    apply natDegree_pow_le.trans
    exact Nat.mul_le_mul_left _ ((natDegree_C_mul_le _ _).trans (deg_fall u hu (i+1)))
  exact (natDegree_sub_le _ _).trans (max_le (est (X+1) (by apply (natDegree_add_le _ _).trans; simp)) (est X (by simp)))



/-- The first N values of a polynomial of degree < N determine all
congruences to zero at natural numbers, via the Newton expansion. -/
lemma extend_dvd (P : ℤ[X]) (N : ℕ) (c : ℤ) (hP : P.natDegree < N)
    (h : ∀ x : ℕ, x < N → c ∣ P.eval x) (x : ℕ) : c ∣ P.eval x := by
  have e := shift_eq_sum_fwdDiff_iter (1:ℤ) P.eval x 0
  rw [nsmul_eq_mul, mul_one, zero_add] at e
  rw [e]
  refine dvd_sum fun i _ => ?_
  rw [nsmul_eq_mul]
  apply dvd_mul_of_dvd_right
  by_cases hi : i < N
  · rw [fwdDiff_iter_eq_sum_shift]
    apply dvd_sum
    intro j hj
    rw [zsmul_eq_mul, nsmul_eq_mul, mul_one, zero_add]
    exact dvd_mul_of_dvd_right (h j (by have := mem_range.mp hj; omega)) _
  · rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (show P.natDegree < i by omega)]
    exact dvd_zero c

lemma interp (p q : List (List ℤ)) (k : ℕ) (hk : k < 23)
    (hp : (co p k).length ≤ 172)
    (hq : ∀ i ≤ k, (co q i).length ≤ 7*(i+1)+3)
    (h : ∀ x < 172, check p q x k = true) (r : ℕ) :
    scale*D*val r (co p k) = ∑ i ∈ range (k+1), val r (co q i)*fg r (k-i) := by
  let m := ((23).factorial:ℤ)^7
  let f := C (m*(scale*D))*rep (co p k)
  let g := ∑ i ∈ range (k+1), rep (co q i)*dg (k-i)
  have fdeg : f.natDegree ≤ 171 :=
    (natDegree_C_mul_le _ _).trans ((deg_rep _).trans (by omega))
  have gdeg : g.natDegree ≤ 171 := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    have ii : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
    exact natDegree_mul_le.trans (le_trans (Nat.add_le_add (deg_rep _) (deg_dg _))
      (by have := hq i ii; omega))
  have ef (x : ℕ) : f.eval (x:ℤ) = m*(scale*D*val x (co p k)) := by simp [f,eval_rep,mul_assoc]
  have eg (x : ℕ) : g.eval (x:ℤ) = m*∑ i ∈ range (k+1), val x (co q i)*fg x (k-i) := by
    rw [mul_sum]
    dsimp [g]
    rw [eval_finsetSum]
    refine sum_congr rfl fun i hi => ?_
    have ii : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [eval_mul,eval_rep,eval_dg _ _ (by omega)]
    dsimp [m]
    ring
  have e : f=g := by
    apply eq_of_degrees_lt_of_eval_index_eq (v:=fun i : ℕ => (i:ℤ)) (range 172)
      (by intro i _ j _ he; exact Int.ofNat_inj.mp he)
    · apply degree_le_natDegree.trans_lt
      rw [card_range]; exact_mod_cast (Nat.lt_succ_of_le fdeg)
    · apply degree_le_natDegree.trans_lt
      rw [card_range]; exact_mod_cast (Nat.lt_succ_of_le gdeg)
    · intro x hx
      rw [ef,eg]
      have ok := h x (mem_range.mp hx)
      congr 1
      simp only [check, Bool.and_eq_true, beq_iff_eq, sum_list, diff_eq] at ok
      exact ok.2
  apply mul_left_cancel₀ (by dsimp [m]; positivity : m ≠ 0)
  rw [← ef,← eg,e]

def conv (u f : ℕ → ℤ) (k : ℕ) := ∑ i ∈ range (k+1), u i*f (k-i)

lemma convolution (n : ℕ) (q : ℤ) (u f : ℕ → ℤ)
    (h : q^n ∣ ∑ i ∈ range n, q^i*f i) :
    q^n ∣ ∑ i ∈ range n, q^i*conv u f i := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    have h' : q^n ∣ ∑ i ∈ range n, q^i*f i := by
      have t := (pow_dvd_pow q (by omega : n ≤ n+1)).trans h
      rw [sum_range_succ] at t
      exact (dvd_add_left (dvd_mul_right _ _)).mp t
    let v := fun i => u (i+1)
    have split (i : ℕ) : conv u f (i+1) = conv v f i+u 0*f (i+1) := by
      simp only [conv,sum_range_succ' _ (i+1),Nat.add_sub_add_right,v,Nat.sub_zero]
    have eq : (∑ i ∈ range (n+1), q^i*conv u f i) =
        q*(∑ i ∈ range n, q^i*conv v f i) + u 0*(∑ i ∈ range (n+1), q^i*f i) := by
      rw [sum_range_succ' _ n, sum_range_succ' (fun i => q^i*f i) n, mul_add,
        mul_sum, mul_sum, ← add_assoc, ← sum_add_distrib]
      congr 1
      · refine sum_congr rfl fun i _ => ?_
        rw [split,pow_succ]; ring
      · simp [conv]
    rw [eq]
    refine dvd_add ?_ (dvd_mul_of_dvd_right h _)
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih v h')

def value (p : List (List ℤ)) (x b : ℤ) :=
  ((List.range 23).map fun i => b^i*val x (co p i)).sum

lemma value_eq (p : List (List ℤ)) (x b : ℤ) :
    value p x b = ∑ i ∈ range 23, b^i*val x (co p i) := sum_list _ _
def pp : List (List ℤ) := [
  [-421689742621972661389943583536616311209585555870728925751609270417865234899852933577544854440310339859555251022638983893446328643380838400000000000000, -3982203145220627935908275555189104950498104257259382437495886020359807369230549294838318817473040942460158766565963267557612461603841638400000000000000, -17427638982380737951622497586617845322518265893370257841009391381864606935526945660626343127124658541199555933510700493184401038475106713600000000000000, -47011423283272259219070757358088396925270703646121236144862212956971406415780761685376245465417891537537994808637972618481434698229114470400000000000000, -87639898925502594435460540223526492063845213928322871802116281541385293408471137411673044579215690156835551648192205062368295378522577305600000000000000, -119823753737574033275029897916411638238329122861053840929602453477926464350669954889441631896541717941441671975200083803969644107388682240000000000000000, -124171827815554127560985051327524744558415728101608278813976652943785963596877346055363083947083096660762974399787337529786539568508436480000000000000000, -98701722584573292953985068998817858759474598243101904589820836112555315254667401998953454194408972616326830605899417560411086017406173184000000000000000, -60104309365453959725765359219365579659818169973526060047135703732755022525989209113785104120804484711684689224509623564793136100890430668800000000000000, -27480767210931080910102401948644055764564070539032319536315761859502104388364776831264454584307269754542563395932626427223552739165968793600000000000000, -9041404684925956300399436429231166904557815893863160758633140824431359090415475685181031120053515408857380145554484362784231867047267532800000000000000, -1939710941537182866433164102341748372176516965741723421174103726782406071065780616357658527097683410659084841739854380930877397180979609600000000000000, -215748137264569014954323805219505779852333200926681366645016160543030041831170484747488244953470020923204381085014393657186746189742080000000000000000],
  [-1754387533417953912872704823483415794961320588566555282387809527490438833236335310448677261988341883657910779252746997821202671757992919040000000000000, -16022701173003016478233413204770723792855990620734209407512672627653942264485957252850806084444648381029721861737406927777883853070522122240000000000000, -67614948346710133014865942718019285767066454661297601633801823870460163184921678893690381554384055027086712780566739765509554566684989194240000000000000, -175392424619338156625846691627863967725096628714677059318024884696234184623681329520633908589254748107210354671286004746676922573594338263040000000000000, -313673397608694528281729619900905342971627748043525655512972894097562408151000399792581186250797159990549593007782314373720231829853154836480000000000000, -410608671647700572628018838199932378720635256278425732182559602952412381000774003302803066761359099457121775027866615143638227614077351362560000000000000, -406750070491431762780101969666656599814092472228737921189898294631648447830726387053228254575511040109767532217211477874610662055123877888000000000000000, -308268776250273336513184784227473995963519238627375948301509030520917284141330964202785069397708806440181531855596380929813643878921205186560000000000000, -178715358762624964992199414417843082939320579079737042355090005279706442200921658311646724496090768466148746401999310594457220937425847582720000000000000, -77675995684318997780568747513239412987746000499315404242000265139161106986880136073427219461240928078947533815143244176961283303777134182400000000000000, -24363974388856810887897651380754879166095937909234407874884604355300449931336180877905933870900807357089716439073350111089422527763998310400000000000000, -5027783429323412568444747645509015411528260609936517528238129850799943653490770096664802734174058199689373534583753220971617891563182489600000000000000, -566688068292079067320569002427842409869770238716325090931715974697294013999299844410006935362457367108308543036317526715373751169324154880000000000000],
  [-3095421123660465628083058704580057175294797344572107185654140562761551613036037770935330862097023807661749562270139170421392076029365846016000000000000, -27199854408569866611435846736322428050740946084389034811590971476017688968271932739084929051378077017979658064013246930712470887978820960256000000000000, -109987867464074362129141772891483549750239593256293043433159685536011015170051357605853819772014576269326074848039624637732701146722229813248000000000000, -272318493576829554908925789495003035175662048099475974776246657140936229551430254450952895711651808107375695451674669611276547006965617786880000000000000, -463175308808449006934103003561819965204949931217025946363962893446582523280186239758718825479530412410759206731582849388148990703762453561344000000000000, -574833506661282750715220942310939938506056713586220677995664784315254260940461791581015906185542685731158495576686054946648583118243563044864000000000000, -538514625673108589632755176454523620576231276573275627575992933571668048055654387728922954016504059606707288126105117704092741793741908475904000000000000, -384477690822655681521754505555707363354901175054982460768796607952158192221466032191011803172083272434658033320413782292165070848290564603904000000000000, -209879905429314605851379529161370998402951466616020142992336106046259394508342100689116062719228040355451281543562677428420558166293328429056000000000000, -86008194852715597928095988577371096628165836365817628155438742671986703615529101882677280187343855197436311330443936606593294344062962237440000000000000, -25814215187477180432261164619864150898605814022393836045510718271983339612486997820691975214362385648524611533370822859861912033850661273600000000000000, -5267825484015116158542771536439174253416145328987100039432674670354465499031115805257017691190949996628201320437499143450909308870274842624000000000000, -651697798238331578179045357910974950387989649967050318313406177052063083823509271401423707800970764619425359780416347990090633875879362560000000000000],
  [-3021969096288040591525857557792767409695612306812632450926483772655620777569986385518895557255120887195565190884115228372606378709950975180800000000000, -25381162097957780890169954662632355792294163730346689699128591963674740821280209679232003689886326603613994706632566244653754492119533433651200000000000, -97543412504103810107081299440673055666934339850383001189696244903784102308500444521530983065570478430812094552907679345838863645904523283660800000000000, -228203301593642205778899489637945653305450941586967939109289947770735138512340034042836263053793361661995235779195560501357563734973920942489600000000000, -364691004232471739819154267396643379567876621231082603093927880939145097439555381661115528253942146426843485593683409839979371506627496011366400000000000, -423024265084923525599710458247774057865744544151082724090071449820492673251905073292931194695900319498638015891888380352475385992489681813504000000000000, -368722005170356464055593402310043264056219891602462877079037946654158694514169196864823315079699315155172146265141282533482203307928015654092800000000000, -243239406624417630274508386412558470245203385588320967486823447365648718566235360603059928098145700621500812085715456967214538214721972076544000000000000, -122977013387423374521877156877489259414912822029210386853356942364368190379994354259225696353620965300108128606719158465684126797748146431590400000000000, -47086102354948219083423458961025190034660715761755030142319315197444853707899713721274046631634447598354022366071909342141360025575483873689600000000000, -13816820941395723916337675207407984772728436955974219468470288720447802501840519343796624242884792630809074340169963208648216962701403671756800000000000, -2979861288919915284764030279323360950485246728705027906017855219254493489876235846302130641025160704109294059287402998911160003159319694540800000000000, -445196501894969932386495885026602966558863014375703077378247724992501965219100775920259230885134702167053192770022345647221683139581365452800000000000],
  [-1785818684001706076732759429698508321110382977653003279633169450015673693927526257287122232767269401843107781658416870647106020091044473654476800000000, -14210244275664048107231373183132365828219344003816931579041354861395425453156668946452752643313991738721156595490709422207834551745042078026956800000000, -51314300138971951037211544361871001587201839473953345142357529050377043837256082592727160013025568254604236472643301237773737702680005734668697600000000, -111781619218942985032864816774117386218184040497626372325410858094960792971196618701492223356357456904550572648627629371941192389968342250264985600000000, -164720013022712079911814782525164758442294022418250837688333739372162156892047965560770298694674521972171449232631197290537161256038765609510502400000000, -174374771347258163584742963957637136217282198966480290856635434041808097481441478960810190801043030926634313457185689020476180007780906530609561600000000, -137290538268091783229852376830107896143423300542149692335731310783303155794998944135279237675265616611660025085409190541319818872053980034026700800000000, -80449192304280610674316604567109750431025144254050313426454954123050364771702504462868567173585714114304642330073302838047211049290774916523622400000000, -36510907310562462660491887858014081081803080129752807115138746342007472576272269692989462689027205954000577329820348159789524998077178511255142400000000, -12940346856242876692661748235468552393959710754304944083242190181373388103739932053462057111749458914732661643742541990340467474907160996374118400000000, -4004271832450782498717869658476740539799185853969227721640797733808492402099927366015007603117827227191331576336336835572211101530073202897715200000000, -1031104856738896154973648007689996421084325813140680541174864795418071381653218776277709657859133674586482840126229406209636412110964276382924800000000, -193137611206736818274650666493350060596618707828599347463678617960191845594531426605333951613178010816918182109794865955785814631561588165836800000000],
  [-656883180513805145797381230677775751243569314357283933402453421674573747470000337383925182612057082925842786008284930353825711208780819070976000000000, -4893354749616317111068733635153653461098300675645177395881627095032267269986298242622149157177828005098812630892110564699790869027516855825203200000000, -16338936109763277263006472943342580810527689403976850468789174562338223473453623436709468624176711702547235808076638268429788286286442204883845120000000, -32429689951062952436071833721899704083257426231205242613355640017495718663033072418594336035963484044773652535292990820563881856875854938599587840000000, -42781822050974326728765069553908022388132811247114407212829433888735264050926200473382889454610997768294371795252561160841528708910969647802613760000000, -39685291031264210564037540817861618746363050549365904843946387178497912321959344292888130022207229975199769059956166698792213439647029028789944320000000, -26694456480198015266552808853278085930727673690406445107843779480848281615089542756284128479530112530849295378614095798279366966095034827239587840000000, -12739379811563272031104655196986634591502002721056420321320403139691325048046851295513742660694754618464658433694912458531602805961225823510855680000000, -5015176135515351587451049205771098468387279392402072861078962004035098263630987574280201361698138910394239825828087852965514618143716729537167360000000, -1771189346701722001757712409087972642026355543149507214085214086273682184840027317359211222972102591497149712296133924669996506891460173029703680000000, -747633711933959940897890333815289699632754347738870809307737078491631152703039431447486944392922586128994813361086204972791962787743488393871360000000, -248514227266608193206440833760820839983926999007561631767977837366909682382119738817372559251319871117844468882074045521097572880957499517173760000000, -50196998188580451780616568855451392707276893420955152280550035811440571312320805879051201058478511943583727465492896000300105045613391988654080000000],
  [-148790545444113499375617944736436968120805807113472766383544247429740406078915817471549658812780352236002030493446702297376777639966912563118080000000, -1019145358338169375893568101614060021070916071194657887200060718477459593785945843077212423558113235497078560898894792289884830916732902239633408000000, -3065040635782412513536071133946365580859816342643745197217085106186078879000604139742670709327976090525395124672153488845782850711265634310160384000000, -5324635570474523315671259891158370301643748937682385475866722314354648368396126927904052498870974102100446578961866063869212167144212995344695296000000, -5884042632386180637371869609164817435721723480151378425448808915070815292390093363622465713120699363605074157153611613803447722946407972652711936000000, -4222360014725920393721088581979786403730116540143136881779803208376703455351778622301866309587347529009862547760456139639382811379418422940008448000000, -1827181957877418588619878701753161514341265775315354992394969710330325762834215791593723795046493024112937314832718312045591146146599235872096256000000, -150327509440889893646229301061845971597799781195630011472535421645798594851901054042274879913145067914680602690736243721205915867726838994305024000000, 127397491386442664728997678654382912992736045481712966602201994243360684291226493167457715871225277543645966246744006651657826764269749436678144000000, 87767239675047957985622183273892107810675671422605176588950779834330222228684626909664779751680850795147883303517447877485004428271048126889984000000, 5654883194984634933901418824569532233274161771808952816304790100980665077336024198572447039607020186184397444522055289760453819014747795226624000000, -3072847348323616367514327375741594093754455938157492796849153878205010115171900116386230397391861137284789157126276582951972452608444989440000000, 18507005113118956153539982464718613878169887506119642899212256138715535825141107478155275710384948008646287789126589087744000000],
  [-19747606254147144809365414194795438571411243084091739708553906496149749202567305963861665493931877488712851730503601695156251511958736851853312000000, -120698042191844253791503884069432456324427215087483848101476674221838124458305497224561542046544931655823125572881283879269603662161296823841587200000, -311411981764282228389193947678563036491780040045240683422783033432902550927656135525320412056012500054100143531163154034018038465331768520035532800000, -433208047598790034762979664502763570880473279288716734186268202984631409741643671639717876368549223921771148984344362324012401959735413030931660800000, -327137325493968405587564502386826405364844356073134959083180499107172512836593470537704251906651945816222067141372091964876825851787746178578841600000, -75870485657372131621375815522832821442995878822597333709705407244061048577393331809458990049455833213742941614871592162335722185340085875372851200000, 103179060950479013514646056958055595613607941365983094064439192319583633380975893895643027410484498323420383146814979115831397537338930388877312000000, 139037926810122011719517938197250237687281682041593614326225913315461218263929091613718101207154446687934082192909438926059830548389716970736844800000, 43495462206046424198312874495659081915897235241480839967431484040064312174120678898797869486986452007009588305238427591346263036622157976788992000000, 10102114104436136500866097058829657492628695252524567445576652800910212977770629017861978337679257721246973797946436281213519539804731434749132800000, 990349713543296260514922716204069996948964665246333861914949110706394144964103458947607159960296918834320596408624292795938554026223206400000, 15284460287176988571885610735476855711500162005473082961389121680545083912295026240502186623319745918985241836089019596800000, -7110390528765029674777629729600542410659076169999470828817785064539730538001978832160198698734746009600000],
  [-1363928759290254985851664110662932277332539269989617056001266740175603857962145813680962859449698795986015324479615565266107218502383899963527987200, -6941476480464993128773234521630237486415876281425413244012904463840180780313134810473658110108249560913049438041636387376967883766187385935061811200, -13235554487015879363720450044285796330571157370573297827936841710187014239386431439912808444408761040353148919240717410973486568727189217041775411200, -8895323341485192437776630332430181320213573064201482726905244093831812621516613297744286203776503144590793062386552165549681798858931580738965708800, 7601033788953982620619595447547574878674243330537897735583747237449426940261702714969772430635549501971090904728845934053581381874679978425637888000, 21892145413649399917718300865177478049523594370057592897529097466168265753003261183209490055516844658268357814094299581140029657516632221721315123200, 22527233499282417731952500030248548511378551794161021171948578034446153938406905342316423966887572811965036575883066416170897110495616910136203878400, 13992822459452603188578348461111360449741571965337642015513973582031131796395972932139849953576588403275741562696948845684147605214703157474340659200, 1336418175566122226136382054669326795423952565081228436274327529792803307698993609694827060830492570744070504611960953721984002039910211356944179200, -172066000815861388578750343513014036482743539315859260269979303048780253138576162592832113956602888940944139724468141245314969558986956800, 3501880156747579408160489865563698457784168649256632724774136586497882156943996743862009740400063373852834691916470681600, 10381465568324689066841270326612922443615872991686997906888401189932791203406890887091570236593555046400, -37357468097262408337117664641835654805119581130683495934275392951128394164375514316800],
  [-35550105706581253003899684763287815427669786930991299039200949167269163764823933948375300168872426413677172414039435000589017333439854044411884320, -109551718707852729483854639581276319780943845077850757396914800853468689361280427400366172433502641897559049968284476066879870445527352466827553280, 31953786921278778077416374257283375672400611806147066647444461615053815067912963897692087465390141022045355417934750793961940304739207413039720160, 604698534073975061783030878797464951985004608447930930085059645484731222017548054313045833469601234826091356223406627068106266750103181940237863680, 1242612478159578282225047213330675535745331209580341761730076566142461136610083895205855888098462907908949943155921835144716740894551073609156664800, 1415989946224072108778919672676921756075158201729549420435826229628799933391078980376373784899070647615563219852909590184470533563493341500119091200, 1060457618408610446142330988884045328166446022515579562197569925238893832623168605625321883705080872774459604361382103948914803898102782977005110880, 524213031625248809557847612599899991169654615279964682415242063241645815789526004872888812099180454081291611478883152625033788797160577611588985600, -464737580724339834566769176070798248558817412266921437378913111159343384133632265732629862314222672086561770370729184854045154358017440, 1695912436416907845555739119722005744046239888796380828556205120345563496783598143890851237800771435444834452039487360, 5036953085755660662062724439513141218265721410112880683205719474245446626687826064442215865769598560, -7482378561841737962939191134405819135814185217844128140655542350409664038280423680, -41813192538269767732498761958209726629001581027056269182307179040],
  [87712849729687848949046744718069322862576922274628610996056347084599567604867290746788550330809849089833027637401325434695936246304111814919948, 1913616472640470676139152653232345076505028729681689417469013837847373942556604489250928811121288849121643049909855281073388185119685404423096811, 7250946552117313254403712961504445948063568705697729888112987532383402649153989839029034591229709021504303972381976874019754044123859869013264999, 11430783577097842011973678774848584807912769042443114897296813519502730988101118773453775870995007303326205973998144483989811862628454271037836751, 8846722782868732952947769925535292715223095218794039907023969846084102546963570426305873124518523070759549486097533774098382289140872266781513403, 3326128195129503754313438559188319753191652082677017330411076541842002851995831891626059160842007635594309103539208827739873559035032914580771454, 311621336669942967826156597446657964333027960785105700668514907918834444056053751379712410974295355005992139193266263709830307819766454569141206, 41965954713396503729430246215312342168199781206006957321581373816072688637196036236848523041072523381576031485408615911433142978896, -227424871350387227765171281312595402217992371818938616276962134386882506023529252732062363281791281331023395974269, 2351369356180960270797701099822156483702580019688982807882770737704505268228879888067356978675139, -832617639669736629172766495645769594617292833421516042462934557193143663024365, 10318262346076898535398182732953205705484568988863344054853343, 3252733988509588629042993387859498206152690],
  [2988297460230267889453212495236703041596337198927425237223646265299396568696440566332949400945445357952329827050131784764561622710545512993410, 4118804648473898144535449380403021802739780298725557306494257545428887808386005888043285218542701102775013583468700404933471817833218248380247, -23044193281563487702626619384509317397439119546112010698204136454567522011443979098708969344745217138789187346200775989483698613089115311539742, -67889991601180242430856312558536565393660145008972520373591217684686327538234979971522934511270098639713044808810078503956466836672716973030295, -67741142255659695302329771081973645584265394221023810063581378070685486509496680138935811532920373979157174624003201151621608774962105548648240, -26481979487612822356494420262424708070494595420372851120168240392333446233875200875824678772270835320470358649977033847370547062355577693999951, 23650917485089877541417666386675415334260738801570224478481604688907717807444484290790012980189710747508268237414387896240161124, 141255916925084714228571241173930942304267895378650599051607627791581354013488280271942231667417362177951919347, 167134054313052677530307198084310285699264446128172882891451032314318167912955291388450723250, 662863516158009395903662262362036140022098104801874735517386810519157975113, -2610511048883335973980719325505484687516876475542611954000, 14787444511148006538465114322433687523912, -5452134775518569214701],
  [51683517808547478125383728315644226378526110366292523479763068992862453593905927576073260511454877684105771068236184348434413548524606972136, 470996928346561270867255993543967189621164480606438984021914095650590214564748453574395599505028877614087008490924727021212370783463348769949, 1376210986716918082832494694594211663576700336437506968610375115888599230757396677108500113226951067138600652747697872165497829922918591830878, 1702648090674126294122457231965219254423344830550241159167763891195535548634151577969685593311793995396542715990953844947634529216853583053181, 798097993032109530455295542929702659326418513579501287175977815326730050224706163673754608189593070018068768751516489807870117452202022417342, 4192648715329234403341782115416836413099409146837147812361880017213409181455766180045154503046905514329509547269287789813934, 27806325267416992669234663413111819164164936657425431122850437165688669639072807572207135382955256611391167, 128924670818364368843723830447170332656563687427354314877473617894031972795709036482418986, -184728702044914266138417237742800672387397758526172367029273892736926265, -1065129862319885033764435088175434726075709761339725303, 2669529514617671902691419004401702547, 12676703334129681675, 37],
  [1884232398384137796743917863013843086142639411788881085285971191238539441914927484280282975980129252291312272158072964408201492745531335133, 5059077367836894234990642185490053174997474769097098280860458256202148067253165030351651267494732912015681749130072944385388124581510893301, 2800647381701949451034144865170208234500234657921397088253641237226371764692373910563920432137794078572513238080856376439438817799110387505, -1242817662361898151691308993154893050632948125490602003859703951115170918422779575570191618787413363880655930933048498508120326420436054912, 554141556457475137275138468152414428428619776532006083684714119167424348764924094861242039589757949228600455821579937779, 3739918667633705682476936039616552538083499933183618354521543590591670965177715865670874205720685639705, -6645559502019048296751182559005829312795040197689784518204393314228197925411083830378, -43103433728981959573134003414220741332892496081314493258273509307864, 85003942071777125173693902491781820422650194756988, -1580211010699622553372203750733559, -150017842225714],
  [-12178506296374066997481759918190833985938283740812131944447922234840100000548362578666219346726967679766192244183823759705974389811889831, -15773444402067939099091329089820503319581880051433194489641008965854015357259778758163838907660292645454722856290530193056432990937251918, -319936191503444097074909366910132620996257852524665915725939368563752840756977206432657380973470768319717325432728749987197090242077768, -2024263041839405795183081296926530286378294733507442774305350874798184752748405846143544107942167420026938139448082342, -3648315220965068551958319557969096843677394743105900806222909989446500468236117299494958830212577563, -15287523285923785370164475218763234899874650144252929709413038695787541549493295127, -18957916550834792508818727692122270207138954935735809363646403177, 82881427640598187908812629793600334393834044436, -263415828667336034261424894136, -69169451209],
  [141981828397085860905587915050895915645732263969694084194268043726705359792620378577911993454649937687085107251642677947567988602658494, -96855404586187766464524611386571788835872753573616220600043840076226830991908503327115807947079372524005150802564670692245610091422, -69600584235832115214108214565918199764175065686337611025444508706153141625000491494679591954684320684882198061724, -681258702105691239016947136809424700726981441727027604933847355368387639444367781453336393652792, 3047912901092143068550321980008756675427593664419115192765991605625303899803320, 5623003731910612086137979081968418266973476212906863603462806, -9017165229998748128993916022916105046248759, -229649029810368955196085613, -331988467],
  [-21146776786102838358548736333922718270792329802725176423274912584813878878499526063676246333074832110977844731468120176334312681, 33483904090813369820098223659721179881896846396722617249223859661837909990846647176390072106698463749964702109, -185667011999124856333251810498190885690075874316605793165469979708575483904718717110366588330, -872039439248789147647084296302513357817587240986074197950479728226954807804, -206765905626207188469647592114264190368645065488071739466, -1697750637665643390606225129315834398374, -27533876264962356714387, 131601],
  [39354342075163380825026913521612069714855952609487462774051816404541146669665266672132926328576717586970587, -205278445136559342274732431161122302284274953572693276956526990669753797246300841029936964, -61054646952187121672529356384062608877442586751472978879850450678464219, 332936888493745832476927806385732319290858847406591660, 1462264658990152985337623976688821773, 1604898196586213170, 31],
  [-9598877225139717475590386015516157757701859610725768737334028017342440369933278916811, -45112914107927538136487296269743559021520761767861484423254332268519, 99923520020036762614919915773204326847635972515066, 744139808381147155868118095800225, 154056796309479],
  [-9103224629241780523768755591602959012839800463199670885051552904, -34351732555247414560682799540049758442751967246, 124856444578437810733002584015, -1465464013308],
  [5593869494003772112554676285303427292983583, 29079117384297884282978473, -251654618],
  [-39573974908635571457555, -19945],
  [-40]]


/-- At each integer abscissa, generate candidate quotient values by
triangular division. Later checks verify them even if division truncates. -/
def w0 (x : ℕ) : ℤ := (D*val x (co pp 0)) / diff x 0
def w1 (x : ℕ) : ℤ := (D*val x (co pp 1) - w0 x*diff x 1) / diff x 0
def w2 (x : ℕ) : ℤ := (D*val x (co pp 2) - w0 x*diff x 2 - w1 x*diff x 1) / diff x 0
def w3 (x : ℕ) : ℤ := (D*val x (co pp 3) - w0 x*diff x 3 - w1 x*diff x 2 - w2 x*diff x 1) / diff x 0
def w4 (x : ℕ) : ℤ := (D*val x (co pp 4) - w0 x*diff x 4 - w1 x*diff x 3 - w2 x*diff x 2 - w3 x*diff x 1) / diff x 0
def w5 (x : ℕ) : ℤ := (D*val x (co pp 5) - w0 x*diff x 5 - w1 x*diff x 4 - w2 x*diff x 3 - w3 x*diff x 2 - w4 x*diff x 1) / diff x 0
def w6 (x : ℕ) : ℤ := (D*val x (co pp 6) - w0 x*diff x 6 - w1 x*diff x 5 - w2 x*diff x 4 - w3 x*diff x 3 - w4 x*diff x 2 - w5 x*diff x 1) / diff x 0
def w7 (x : ℕ) : ℤ := (D*val x (co pp 7) - w0 x*diff x 7 - w1 x*diff x 6 - w2 x*diff x 5 - w3 x*diff x 4 - w4 x*diff x 3 - w5 x*diff x 2 - w6 x*diff x 1) / diff x 0
def w8 (x : ℕ) : ℤ := (D*val x (co pp 8) - w0 x*diff x 8 - w1 x*diff x 7 - w2 x*diff x 6 - w3 x*diff x 5 - w4 x*diff x 4 - w5 x*diff x 3 - w6 x*diff x 2 - w7 x*diff x 1) / diff x 0
def w9 (x : ℕ) : ℤ := (D*val x (co pp 9) - w0 x*diff x 9 - w1 x*diff x 8 - w2 x*diff x 7 - w3 x*diff x 6 - w4 x*diff x 5 - w5 x*diff x 4 - w6 x*diff x 3 - w7 x*diff x 2 - w8 x*diff x 1) / diff x 0
def w10 (x : ℕ) : ℤ := (D*val x (co pp 10) - w0 x*diff x 10 - w1 x*diff x 9 - w2 x*diff x 8 - w3 x*diff x 7 - w4 x*diff x 6 - w5 x*diff x 5 - w6 x*diff x 4 - w7 x*diff x 3 - w8 x*diff x 2 - w9 x*diff x 1) / diff x 0
def w11 (x : ℕ) : ℤ := (D*val x (co pp 11) - w0 x*diff x 11 - w1 x*diff x 10 - w2 x*diff x 9 - w3 x*diff x 8 - w4 x*diff x 7 - w5 x*diff x 6 - w6 x*diff x 5 - w7 x*diff x 4 - w8 x*diff x 3 - w9 x*diff x 2 - w10 x*diff x 1) / diff x 0
def w12 (x : ℕ) : ℤ := (D*val x (co pp 12) - w0 x*diff x 12 - w1 x*diff x 11 - w2 x*diff x 10 - w3 x*diff x 9 - w4 x*diff x 8 - w5 x*diff x 7 - w6 x*diff x 6 - w7 x*diff x 5 - w8 x*diff x 4 - w9 x*diff x 3 - w10 x*diff x 2 - w11 x*diff x 1) / diff x 0
def w13 (x : ℕ) : ℤ := (D*val x (co pp 13) - w0 x*diff x 13 - w1 x*diff x 12 - w2 x*diff x 11 - w3 x*diff x 10 - w4 x*diff x 9 - w5 x*diff x 8 - w6 x*diff x 7 - w7 x*diff x 6 - w8 x*diff x 5 - w9 x*diff x 4 - w10 x*diff x 3 - w11 x*diff x 2 - w12 x*diff x 1) / diff x 0
def w14 (x : ℕ) : ℤ := (D*val x (co pp 14) - w0 x*diff x 14 - w1 x*diff x 13 - w2 x*diff x 12 - w3 x*diff x 11 - w4 x*diff x 10 - w5 x*diff x 9 - w6 x*diff x 8 - w7 x*diff x 7 - w8 x*diff x 6 - w9 x*diff x 5 - w10 x*diff x 4 - w11 x*diff x 3 - w12 x*diff x 2 - w13 x*diff x 1) / diff x 0
def w15 (x : ℕ) : ℤ := (D*val x (co pp 15) - w0 x*diff x 15 - w1 x*diff x 14 - w2 x*diff x 13 - w3 x*diff x 12 - w4 x*diff x 11 - w5 x*diff x 10 - w6 x*diff x 9 - w7 x*diff x 8 - w8 x*diff x 7 - w9 x*diff x 6 - w10 x*diff x 5 - w11 x*diff x 4 - w12 x*diff x 3 - w13 x*diff x 2 - w14 x*diff x 1) / diff x 0
def w16 (x : ℕ) : ℤ := (D*val x (co pp 16) - w0 x*diff x 16 - w1 x*diff x 15 - w2 x*diff x 14 - w3 x*diff x 13 - w4 x*diff x 12 - w5 x*diff x 11 - w6 x*diff x 10 - w7 x*diff x 9 - w8 x*diff x 8 - w9 x*diff x 7 - w10 x*diff x 6 - w11 x*diff x 5 - w12 x*diff x 4 - w13 x*diff x 3 - w14 x*diff x 2 - w15 x*diff x 1) / diff x 0
def w17 (x : ℕ) : ℤ := (D*val x (co pp 17) - w0 x*diff x 17 - w1 x*diff x 16 - w2 x*diff x 15 - w3 x*diff x 14 - w4 x*diff x 13 - w5 x*diff x 12 - w6 x*diff x 11 - w7 x*diff x 10 - w8 x*diff x 9 - w9 x*diff x 8 - w10 x*diff x 7 - w11 x*diff x 6 - w12 x*diff x 5 - w13 x*diff x 4 - w14 x*diff x 3 - w15 x*diff x 2 - w16 x*diff x 1) / diff x 0
def w18 (x : ℕ) : ℤ := (D*val x (co pp 18) - w0 x*diff x 18 - w1 x*diff x 17 - w2 x*diff x 16 - w3 x*diff x 15 - w4 x*diff x 14 - w5 x*diff x 13 - w6 x*diff x 12 - w7 x*diff x 11 - w8 x*diff x 10 - w9 x*diff x 9 - w10 x*diff x 8 - w11 x*diff x 7 - w12 x*diff x 6 - w13 x*diff x 5 - w14 x*diff x 4 - w15 x*diff x 3 - w16 x*diff x 2 - w17 x*diff x 1) / diff x 0
def w19 (x : ℕ) : ℤ := (D*val x (co pp 19) - w0 x*diff x 19 - w1 x*diff x 18 - w2 x*diff x 17 - w3 x*diff x 16 - w4 x*diff x 15 - w5 x*diff x 14 - w6 x*diff x 13 - w7 x*diff x 12 - w8 x*diff x 11 - w9 x*diff x 10 - w10 x*diff x 9 - w11 x*diff x 8 - w12 x*diff x 7 - w13 x*diff x 6 - w14 x*diff x 5 - w15 x*diff x 4 - w16 x*diff x 3 - w17 x*diff x 2 - w18 x*diff x 1) / diff x 0
def w20 (x : ℕ) : ℤ := (D*val x (co pp 20) - w0 x*diff x 20 - w1 x*diff x 19 - w2 x*diff x 18 - w3 x*diff x 17 - w4 x*diff x 16 - w5 x*diff x 15 - w6 x*diff x 14 - w7 x*diff x 13 - w8 x*diff x 12 - w9 x*diff x 11 - w10 x*diff x 10 - w11 x*diff x 9 - w12 x*diff x 8 - w13 x*diff x 7 - w14 x*diff x 6 - w15 x*diff x 5 - w16 x*diff x 4 - w17 x*diff x 3 - w18 x*diff x 2 - w19 x*diff x 1) / diff x 0
def w21 (x : ℕ) : ℤ := (D*val x (co pp 21) - w0 x*diff x 21 - w1 x*diff x 20 - w2 x*diff x 19 - w3 x*diff x 18 - w4 x*diff x 17 - w5 x*diff x 16 - w6 x*diff x 15 - w7 x*diff x 14 - w8 x*diff x 13 - w9 x*diff x 12 - w10 x*diff x 11 - w11 x*diff x 10 - w12 x*diff x 9 - w13 x*diff x 8 - w14 x*diff x 7 - w15 x*diff x 6 - w16 x*diff x 5 - w17 x*diff x 4 - w18 x*diff x 3 - w19 x*diff x 2 - w20 x*diff x 1) / diff x 0
def w22 (x : ℕ) : ℤ := (D*val x (co pp 22) - w0 x*diff x 22 - w1 x*diff x 21 - w2 x*diff x 20 - w3 x*diff x 19 - w4 x*diff x 18 - w5 x*diff x 17 - w6 x*diff x 16 - w7 x*diff x 15 - w8 x*diff x 14 - w9 x*diff x 13 - w10 x*diff x 12 - w11 x*diff x 11 - w12 x*diff x 10 - w13 x*diff x 9 - w14 x*diff x 8 - w15 x*diff x 7 - w16 x*diff x 6 - w17 x*diff x 5 - w18 x*diff x 4 - w19 x*diff x 3 - w20 x*diff x 2 - w21 x*diff x 1) / diff x 0

def w (x k : ℕ) : ℤ := ([w0 x, w1 x, w2 x, w3 x, w4 x, w5 x, w6 x, w7 x, w8 x, w9 x, w10 x, w11 x, w12 x, w13 x, w14 x, w15 x, w16 x, w17 x, w18 x, w19 x, w20 x, w21 x, w22 x][k]?).getD 0

/-- Recover small signed coefficients from a single large-base value.
Both the polynomial identity and integer-valuedness are then certified
independently. No correctness of the reconstruction is assumed. -/
def base : ℕ := 596143540225991923146302416688458341289203474674553062792993127033853365765018588197722567551977295508215323031793155057153946025631943349443566464703583960364782216884718655637955371883889285523680681542682622992485998454422254346205188269982058330848165814218528432304958458516472675321199923576436128746194040030388187813654706961312852788047760914640519973439182188222756017424664821230981616162111762973371192278908910941031147045555738506834254728517124812756790583181174762115337827697771072593076558961853936203969690859453400618497370766001868317217344149071638768630396860838478405181466899321747678290733613480879657473540096
def unpack : ℕ → ℤ → List ℤ
  | 0, _ => []
  | n+1, z =>
    let y := (z+↑(base/2)) / (base:ℤ)
    (z-y*base) :: unpack n y

def raw (i : ℕ) := scale * w base i

def qq : List (List ℤ) := (List.range 23).map fun i =>
  unpack (7*(i+1)) (raw i)

def bound (u : List ℤ) : ℕ := u.foldr (fun a s => a.natAbs+172*s) 0
def safe (i : ℕ) : Bool :=
  (val base (co qq i) == raw i) && (decide (bound (co qq i) < base/4))

def readVal (x i : ℕ) : ℤ :=
  (raw i + (base:ℤ)/2) % ((base:ℤ) - x) - (base:ℤ)/2

def fastCheck (x k : ℕ) :=
  (readVal x k % scale == 0) &&
  (scale * D * val x (co pp k) ==
    ((List.range (k+1)).map (fun i => readVal x i * diff x (k-i))).sum)
lemma eval_bound (x : ℕ) (hx : x < 172) (u : List ℤ) :
    (val x u).natAbs ≤ bound u := by
  induction u with
  | nil => simp [val,bound]
  | cons a u ih =>
    change (a + x*val x u).natAbs ≤ a.natAbs + 172*bound u
    apply (Int.natAbs_add_le _ _).trans
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.add_le_add_left (Nat.mul_le_mul hx.le ih) _

lemma eval_congr (x : ℕ) (u : List ℤ) :
    val base u ≡ val x u [ZMOD ((base:ℤ) - x)] := by
  induction u with
  | nil => exact Int.ModEq.refl _
  | cons a u ih =>
    have h : (x:ℤ) ≡ (base:ℤ) [ZMOD ((base:ℤ) - x)] :=
      Int.modEq_iff_dvd.mpr (dvd_refl _)
    exact Int.ModEq.add_left a (h.symm.mul ih)

/-- Evaluate a polynomial at x by reducing its value at the large base
modulo base − x. The verified bound makes the signed representative unique. -/
lemma read_eq (x i : ℕ) (hx : x < 172) (hs : safe i = true) :
    readVal x i = val x (co qq i) := by
  simp only [safe, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
  have hv := (eval_bound x hx (co qq i)).trans_lt hs.2
  have h := Int.ModEq.add_right ((base:ℤ)/2) (eval_congr x (co qq i))
  have hb : 4*172 < base := by decide
  rw [hs.1] at h
  unfold readVal
  change (_ : ℤ) % _ = _ % _ at h
  rw [h, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

lemma read_check (x k : ℕ) (hx : x < 172) (hk : k < 23)
    (hs : ∀ i < 23, safe i = true) (h : fastCheck x k = true) :
    check pp qq x k = true := by
  simp only [check, fastCheck, Bool.and_eq_true, beq_iff_eq, sum_list] at h ⊢
  refine ⟨by rw [← read_eq x k hx (hs _ hk)]; exact h.1, h.2.trans ?_⟩
  refine sum_congr rfl fun i hi => ?_
  have he := mem_range.mp hi
  rw [read_eq x i hx (hs i (by omega))]


/-- A certificate for a half-open interval of quotient polynomials.
The interval is split into small blocks to bound kernel memory. -/
structure SafeSpan (lo hi : ℕ) : Type where
  spec : ∀ x, lo ≤ x → x < hi → safe x = true

def certifyBound (lo hi : ℕ)
    (h : ((List.range (hi-lo)).all fun j =>
      safe (j+lo)) = true) :
    SafeSpan lo hi := by
  constructor
  intro x hl hu
  have e := List.all_eq_true.mp h (x-lo) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hl] at e
  exact e

def joinBounds {u v w : ℕ} (a : SafeSpan u v) (b : SafeSpan v w) : SafeSpan u w := by
  constructor
  intro x lo hi
  rcases lt_or_ge x v with e|e
  · exact a.spec x lo e
  · exact b.spec x e hi

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def boundPart0 : SafeSpan 0 3 := certifyBound 0 3 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def boundPart3 : SafeSpan 3 6 := certifyBound 3 6 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def boundPart6 : SafeSpan 6 9 := certifyBound 6 9 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def boundPart9 : SafeSpan 9 12 := certifyBound 9 12 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def boundPart12 : SafeSpan 12 15 := certifyBound 12 15 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def boundPart15 : SafeSpan 15 18 := certifyBound 15 18 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def boundPart18 : SafeSpan 18 21 := certifyBound 18 21 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def boundPart21 : SafeSpan 21 23 := certifyBound 21 23 (by decide +kernel)

lemma allSafe : ∀ i < 23, safe i = true := by
  have total : SafeSpan 0 23 := (joinBounds (joinBounds (joinBounds boundPart0 boundPart3) (joinBounds boundPart6 boundPart9)) (joinBounds (joinBounds boundPart12 boundPart15) (joinBounds boundPart18 boundPart21)))
  exact fun i hi => total.spec i (Nat.zero_le _) hi


/-- A certificate for a half-open interval of interpolation points.
The interval is split into small blocks to bound kernel memory. -/
structure Checked (lo hi : ℕ) : Type where
  spec : ∀ x, lo ≤ x → x < hi → ((List.range 23).all fun k => fastCheck x k) = true

def certify (lo hi : ℕ)
    (h : ((List.range (hi-lo)).all fun j =>
      (List.range 23).all fun k => fastCheck (j+lo) k) = true) :
    Checked lo hi := by
  constructor
  intro x hl hu
  have e := List.all_eq_true.mp h (x-lo) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hl] at e
  exact e

def joinChecks {u v w : ℕ} (a : Checked u v) (b : Checked v w) : Checked u w := by
  constructor
  intro x lo hi
  rcases lt_or_ge x v with e|e
  · exact a.spec x lo e
  · exact b.spec x e hi

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part0 : Checked 0 3 := certify 0 3 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part3 : Checked 3 6 := certify 3 6 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part6 : Checked 6 9 := certify 6 9 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part9 : Checked 9 12 := certify 9 12 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part12 : Checked 12 15 := certify 12 15 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part15 : Checked 15 18 := certify 15 18 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part18 : Checked 18 21 := certify 18 21 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part21 : Checked 21 24 := certify 21 24 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part24 : Checked 24 27 := certify 24 27 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part27 : Checked 27 30 := certify 27 30 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part30 : Checked 30 33 := certify 30 33 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part33 : Checked 33 36 := certify 33 36 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part36 : Checked 36 39 := certify 36 39 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part39 : Checked 39 42 := certify 39 42 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part42 : Checked 42 45 := certify 42 45 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part45 : Checked 45 48 := certify 45 48 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part48 : Checked 48 51 := certify 48 51 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part51 : Checked 51 54 := certify 51 54 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part54 : Checked 54 57 := certify 54 57 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part57 : Checked 57 60 := certify 57 60 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part60 : Checked 60 63 := certify 60 63 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part63 : Checked 63 66 := certify 63 66 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part66 : Checked 66 69 := certify 66 69 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part69 : Checked 69 72 := certify 69 72 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part72 : Checked 72 75 := certify 72 75 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part75 : Checked 75 78 := certify 75 78 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part78 : Checked 78 81 := certify 78 81 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part81 : Checked 81 84 := certify 81 84 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part84 : Checked 84 87 := certify 84 87 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part87 : Checked 87 90 := certify 87 90 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part90 : Checked 90 93 := certify 90 93 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part93 : Checked 93 96 := certify 93 96 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part96 : Checked 96 99 := certify 96 99 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part99 : Checked 99 102 := certify 99 102 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part102 : Checked 102 105 := certify 102 105 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part105 : Checked 105 108 := certify 105 108 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part108 : Checked 108 111 := certify 108 111 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part111 : Checked 111 114 := certify 111 114 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part114 : Checked 114 117 := certify 114 117 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part117 : Checked 117 120 := certify 117 120 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part120 : Checked 120 123 := certify 120 123 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part123 : Checked 123 126 := certify 123 126 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part126 : Checked 126 129 := certify 126 129 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part129 : Checked 129 132 := certify 129 132 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part132 : Checked 132 135 := certify 132 135 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part135 : Checked 135 138 := certify 135 138 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part138 : Checked 138 141 := certify 138 141 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part141 : Checked 141 144 := certify 141 144 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part144 : Checked 144 147 := certify 144 147 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part147 : Checked 147 150 := certify 147 150 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part150 : Checked 150 153 := certify 150 153 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part153 : Checked 153 156 := certify 153 156 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part156 : Checked 156 159 := certify 156 159 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part159 : Checked 159 162 := certify 159 162 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part162 : Checked 162 165 := certify 162 165 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part165 : Checked 165 168 := certify 165 168 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part168 : Checked 168 171 := certify 168 171 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def part171 : Checked 171 172 := certify 171 172 (by decide +kernel)

theorem allChecks : ((List.range 172).all fun x => (List.range 23).all fun k => fastCheck x k) = true := by
  have total : Checked 0 172 := (joinChecks (joinChecks (joinChecks (joinChecks (joinChecks part0 (joinChecks part3 part6)) (joinChecks (joinChecks part9 part12) (joinChecks part15 part18))) (joinChecks (joinChecks part21 (joinChecks part24 part27)) (joinChecks (joinChecks part30 part33) (joinChecks part36 part39)))) (joinChecks (joinChecks (joinChecks part42 (joinChecks part45 part48)) (joinChecks (joinChecks part51 part54) (joinChecks part57 part60))) (joinChecks (joinChecks (joinChecks part63 part66) (joinChecks part69 part72)) (joinChecks (joinChecks part75 part78) (joinChecks part81 part84))))) (joinChecks (joinChecks (joinChecks (joinChecks part87 (joinChecks part90 part93)) (joinChecks (joinChecks part96 part99) (joinChecks part102 part105))) (joinChecks (joinChecks part108 (joinChecks part111 part114)) (joinChecks (joinChecks part117 part120) (joinChecks part123 part126)))) (joinChecks (joinChecks (joinChecks part129 (joinChecks part132 part135)) (joinChecks (joinChecks part138 part141) (joinChecks part144 part147))) (joinChecks (joinChecks (joinChecks part150 part153) (joinChecks part156 part159)) (joinChecks (joinChecks part162 part165) (joinChecks part168 part171))))))
  exact List.all_eq_true.mpr fun x hx => total.spec x (Nat.zero_le _) (List.mem_range.mp hx)

lemma integral (x : ℕ) (b : ℤ)
    (hd : b^23 ∣ ∑ i ∈ range 23, b^i*fg x i) :
    b^23 ∣ D*value pp x b := by
  have sizes : ((List.range 23).all fun i =>
      decide ((co pp i).length ≤ 172) && decide ((co qq i).length ≤ 7*(i+1)+3)) = true := by
    decide +kernel
  simp only [List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq] at sizes
  have chk := allChecks
  simp only [List.all_eq_true,List.mem_range] at chk
  have divs (i : ℕ) (hi : i < 23) : scale ∣ val x (co qq i) := by
    rw [← eval_rep]
    apply extend_dvd _ 172
    · have e := (sizes i hi).2
      exact (deg_rep _).trans_lt (by omega)
    · intro y hy
      have ok := read_check y i hy hi allSafe (chk y hy i hi)
      simp only [check, Bool.and_eq_true, beq_iff_eq] at ok
      rw [eval_rep]
      exact Int.dvd_of_emod_eq_zero ok.1
  let u (i : ℕ) := val x (co qq i) / scale
  have e (k : ℕ) (hk : k < 23) : D*val x (co pp k) = conv u (fg x) k := by
    apply mul_left_cancel₀ (by decide : scale ≠ 0)
    rw [← mul_assoc, interp pp qq k hk (sizes k hk).1 (fun i hi => (sizes i (by omega)).2)
      (fun z hz => read_check z k hz hk allSafe (chk z hz k hk)) x, conv, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have ii : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
    dsimp [u]
    rw [← mul_assoc, Int.mul_ediv_cancel' (divs i (by omega))]
  rw [value_eq, mul_sum]
  convert convolution 23 b u (fg x) hd using 1
  apply sum_congr rfl
  intro i hi
  rw [← e i (mem_range.mp hi)]
  ring

def cost (v : List ℤ) : ℕ := v.foldr (fun z s => z.natAbs+322695*1000^4*s) 0
def total (p : List (List ℤ)) : ℕ :=
  ((List.range 23).map (fun i => 1000^(7*i)*cost (co p i))).sum

lemma scaled (a x : ℕ) (ha : 1000 ≤ a) (hx : x ≤ 322695*a^4)
    (v : List ℤ) (n : ℕ) (hv : 4*(v.length-1) ≤ n) :
    1000^n*(val x v).natAbs ≤ a^n*cost v := by
  induction v generalizing n with
  | nil => simp [val,cost]
  | cons z u ih =>
    have t : 1000^n*z.natAbs ≤ a^n*z.natAbs := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ha _)
    cases u with
    | nil => simpa [val,cost] using t
    | cons w u =>
      simp only [List.length_cons] at hv
      have p := ih (n-4) (by simp only [List.length_cons]; omega)
      have e : 1000^n*x*(val x (w::u)).natAbs ≤ a^n*(322695*1000^4*cost (w::u)) := by
        calc
          _ ≤ 1000^n*(322695*a^4)*(val x (w::u)).natAbs := by gcongr
          _ = (322695*1000^4*a^4)*(1000^(n-4)*(val x (w::u)).natAbs) := by
            rw [show 1000^n = 1000^4*1000^(n-4) by rw [← pow_add, Nat.add_sub_of_le (by omega)]]
            ring
          _ ≤ (322695*1000^4*a^4)*(a^(n-4)*cost (w::u)) := Nat.mul_le_mul_left _ p
          _ = _ := by
            rw [show a^n = a^4*a^(n-4) by rw [← pow_add, Nat.add_sub_of_le (by omega)]]
            ring
      change 1000^n*(z+(x:ℤ)*val x (w::u)).natAbs ≤ a^n*(z.natAbs+322695*1000^4*cost (w::u))
      apply (Nat.mul_le_mul_left _ (Int.natAbs_add_le _ _)).trans
      rw [Int.natAbs_mul,Int.natAbs_natCast,mul_add,mul_add,← mul_assoc]
      exact Nat.add_le_add t e

lemma upper (a x : ℕ) (ha : 1000 ≤ a) (hx : x ≤ 322695*a^4)
    (p : List (List ℤ)) (hs : ∀ i < 23, 4*((co p i).length-1)+7*i ≤ 161)
    (hcost : 1*total p < 1000^161) :
    1*(value p x ((a:ℤ)^7)).natAbs < a^161 := by
  have e (i : ℕ) (hi : i ∈ range 23) :
      1000^161*((((a:ℤ)^7)^i*val x (co p i))).natAbs ≤ a^161*(1000^(7*i)*cost (co p i)) := by
    have u := hs i (mem_range.mp hi)
    have p' := scaled a x ha hx (co p i) (161-7*i) (by omega)
    rw [Int.natAbs_mul, Int.natAbs_pow,Int.natAbs_pow,Int.natAbs_natCast, ← pow_mul,
      show (1000:ℕ)^161 = 1000^(7*i)*1000^(161-7*i) by rw [← pow_add, Nat.add_sub_of_le (by omega)],
      show a^161 = a^(7*i)*a^(161-7*i) by rw [← pow_add, Nat.add_sub_of_le (by omega)]]
    linarith only [Nat.mul_le_mul_left (a^(7*i)*1000^(7*i)) p']
  have h := sum_le_sum e
  rw [← mul_sum,← mul_sum] at h
  have v : 1000^161*(value p x ((a:ℤ)^7)).natAbs ≤ a^161*total p := by
    rw [value_eq, total, sum_list]
    exact (Nat.mul_le_mul_left _ (Int.natAbs_sum_le _ _)).trans h
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (1000^161))
  linarith only [v,Nat.mul_lt_mul_of_pos_left hcost (by positivity : 0 < a^161)]

lemma parity (p : List (List ℤ)) (x a : ℤ) (ho : Odd a)
    (z : value p 0 1 % 2 = 1) (o : value p 1 1 % 2 = 1) :
    value p x (a^7) ≠ 0 := by
  have ex : x ≡ x%2 [ZMOD 2] := by simp [Int.ModEq]
  have ea : a^7 ≡ 1 [ZMOD 2] := by
    obtain ⟨t,ht⟩ := ho.pow (n:=7)
    change (a^7)%2 = 1%2
    omega
  have ev (u : List ℤ) : val x u ≡ val (x%2) u [ZMOD 2] := by
    induction u with
    | nil => rfl
    | cons b u ih =>
      change b+x*val x u ≡ b+x%2*val (x%2) u [ZMOD 2]
      exact (Int.ModEq.refl b).add (ex.mul ih)
  have eq (s : Finset ℕ) : (∑ i ∈ s, (a^7)^i*val x (co p i)) ≡
      (∑ i ∈ s, (1:ℤ)^i*val (x%2) (co p i)) [ZMOD 2] := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi,sum_insert hi]
      exact ((ea.pow i).mul (ev _)).add ih
  have e : value p x (a^7) % 2 = value p (x%2) 1 % 2 := by
    rw [value_eq,value_eq]; exact eq _
  intro h
  rw [h] at e
  rcases show x%2=0 ∨ x%2=1 by omega with h|h <;> rw [h] at e <;> omega


def row (a k : ℕ) := ∑ i ∈ range (k+1), (k.choose i*a^i)^7

lemma row_test (a r : ℕ) (ha : 0 < a) (hj : 23 ≤ r)
    (test : row a r ≡ row a (r+1) [MOD a^(7*(r+1))]) :
    ((a:ℤ)^7)^23 ∣ ∑ i ∈ range 23, ((a:ℤ)^7)^i*fg r i := by
  let j : ℕ := 23
  let l : ℕ := 7
  have hl : 0 < l := by decide
  change j ≤ r at hj
  change row a r ≡ row a (r+1) [MOD a^(l*(r+1))] at test
  let q := (a:ℤ)^l
  let f (i : ℕ) := q^i*fg r i
  have eq : (∑ i ∈ range (r+1+1), (((r+1).choose i:ℤ)*(a:ℤ)^i)^l) -
      (∑ i ∈ range (r+1), ((r.choose i:ℤ)*(a:ℤ)^i)^l) = q*∑ i ∈ range (r+1), f i := by
    have ex : (∑ i ∈ range (r+1), ((r.choose i:ℤ)*(a:ℤ)^i)^l) =
        ∑ i ∈ range (r+1+1), ((r.choose i:ℤ)*(a:ℤ)^i)^l := by
      rw [sum_range_succ _ (r+1)]; simp [zero_pow hl.ne']
    rw [ex,← sum_sub_distrib,sum_range_succ' _ (r+1),mul_sum]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_pow, sub_self, add_zero]
    refine sum_congr rfl fun i _ => ?_
    dsimp [f,fg,q,l]
    rw [pow_succ (a:ℤ) i]
    ring
  have hd := Nat.modEq_iff_dvd.mp test
  unfold row at hd
  change ((a^(l*(r+1)):ℕ):ℤ) ∣ ((∑ i ∈ range (r+1+1), ((r+1).choose i*a^i)^l:ℕ):ℤ) - ((∑ i ∈ range (r+1), (r.choose i*a^i)^l:ℕ):ℤ) at hd
  push_cast at hd
  rw [eq,pow_mul] at hd
  have hd' : q^(j+1) ∣ q*∑ i ∈ range (r+1), f i := (pow_dvd_pow q (by omega : j+1 ≤ r+1)).trans hd
  rw [pow_succ',mul_dvd_mul_iff_left (by dsimp [q]; positivity : q ≠ 0)] at hd'
  have endd : q^j ∣ ∑ i ∈ range (r+1-j), f (j+i) := by
    exact dvd_sum fun i _ => dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  rw [show r+1=j+(r+1-j) by omega,sum_range_add] at hd'
  exact (dvd_add_left endd).mp hd'

set_option maxRecDepth 8192 in
theorem power7 (a r : ℕ) (ha : 1000 ≤ a) (ho : Odd a) (hr : a ≤ r)
    (hu : r+1 < 128*(a+1)^4*7^4) :
    ¬ row a r ≡ row a (r+1) [MOD a^(7*(r+1))] := by
  intro test
  have h := integral r ((a:ℤ)^7) (row_test a r (by omega) (by omega) test)
  have dv := Int.natAbs_dvd_natAbs.mpr h
  rw [← pow_mul,Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_mul,
    show D.natAbs = 1 by decide] at dv
  have hv : r ≤ 322695*a^4 := by
    have t := Nat.pow_le_pow_left (by omega : 100*(a+1) ≤ 101*a) 4
    linarith only [hu,t,show 0 ≤ a^4 by positivity]
  have hs : ((List.range 23).all fun i => decide (4*((co pp i).length-1)+7*i ≤ 161)) = true := by
    decide +kernel
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at hs
  have up := upper a r ha hv pp hs (by decide +kernel)
  have z := Nat.eq_zero_of_dvd_of_lt dv up
  have oh : Odd (a:ℤ) := by
    obtain ⟨u,hu⟩ := ho
    exact ⟨u,by exact_mod_cast hu⟩
  have ne := parity pp r a oh (by decide +kernel) (by decide +kernel)
  exact ne (Int.natAbs_eq_zero.mp (by omega))

end Power7


theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R2_H3_R1.H2 := by
  intro a l r ha ho hl hu bridge _ hr bound hd
  rcases show l=3 ∨ l=4 ∨ l=5 ∨ l=6 ∨ l=7 by omega with h|h|h|h|h <;> subst l
  · exact Cubic.cubic a r (by omega) ho hr bound hd
  · exact Power4.power4 a r (by omega) ho hr bound
  · exact Power5.power5 a r (by omega) ho hr bound
  · exact Power6.power6 a r (by omega) ho hr bound
  · exact Power7.power7 a r (by omega) ho hr bound
