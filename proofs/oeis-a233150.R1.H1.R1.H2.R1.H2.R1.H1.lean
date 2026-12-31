import OMAReductions.R_oeis_a233150_R1_H1_R1_H2_R1_H2_R1

/-!
Zhi-Wei Sun, OEIS A233150, https://oeis.org/A233150.
All n from 307 to 1000, with no parity or compositeness hypotheses.
A byte per n gives an exponent k between 1 and 143. We certify the
prime p with zero-based rank n-1-k and the primality of 2^k+p.
In particular the n=352 row uses k=143, p=1289.

The table of consecutive primes is verified using counts on the
intervening gaps. The second prime in each row is established by
a factorial coprimality check or a Lucas certificate.
-/

namespace PowerIndex

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/401642
-- Adapt our rank argument to return the count and primality together.
private def pc (n : ℕ) : Bool :=
  if 256 < n ∧ n < 257*257 then decide (n.Coprime (Nat.factorial 256))
  else if 1000 < n ∧ n < 1001*1001 then decide (n.Coprime (Nat.factorial 1000))
  else decide n.Prime

private theorem pc_iff (n : ℕ) : pc n = true ↔ n.Prime := by
  unfold pc
  split
  · rename_i h
    rw [decide_eq_true_eq, Nat.coprime_factorial_iff (by omega : n ≠ 1)]
    constructor
    · intro hmin
      by_contra hnp
      have small := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
      have big := Nat.mul_self_le_mul_self (show 257 ≤ n.minFac by omega)
      rw [sq] at small
      omega
    · intro hp
      rw [hp.minFac_eq]
      exact h.1
  · split
    · rename_i h
      rw [decide_eq_true_eq, Nat.coprime_factorial_iff (by omega : n ≠ 1)]
      constructor
      · intro hmin
        by_contra hnp
        have small := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
        have big := Nat.mul_self_le_mul_self (show 1001 ≤ n.minFac by omega)
        rw [sq] at small
        omega
      · intro hp
        rw [hp.minFac_eq]
        exact h.1
    · exact decide_eq_true_iff

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/566e44db96f05f9ab94bb3b38607484152261ef8/proofs/oeis-a232465.R1.H1.R1.H1.lean (via LTS Wiki)
-- Credit: @jmillertasirio for gc, gc_eq and the gap counting idea.
private def gc (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | g + 1 => gc a g + if pc (a + g) then 1 else 0

private theorem gc_eq (a : ℕ) : ∀ g, Nat.count (fun k => Nat.Prime (a + k)) g = gc a g := by
  intro g
  induction g with
  | zero => simp [gc]
  | succ g ih =>
    rw [Nat.count_succ, ih, gc]
    have e : (pc (a + g) = true) ↔ Nat.Prime (a + g) := pc_iff _
    by_cases h : Nat.Prime (a + g) <;> simp [h, e]

private def chain : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f+1, a, w =>
    let b := w % 65536
    decide (a ≤ b) && pc b && (gc a (b-a) == 0) &&
      chain f (b+1) (w >>> 16)

private theorem chain_sound (f a w c : ℕ) (hc : Nat.count Nat.Prime a = c)
    (h : chain f a w = true) (i : ℕ) (hi : i < f) :
    ((w >>> (16*i)) % 65536).Prime ∧ Nat.count Nat.Prime ((w >>> (16*i)) % 65536) = c+i := by
  induction f generalizing a w c i with
  | zero => omega
  | succ f ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq, pc_iff, beq_iff_eq] at h
    obtain ⟨⟨⟨hab, hp⟩, hg⟩, ht⟩ := h
    have hb : Nat.count Nat.Prime (w % 65536) = c := by
      calc
        _ = Nat.count Nat.Prime (a + (w % 65536 - a)) := by rw [Nat.add_sub_of_le hab]
        _ = c := by rw [Nat.count_add, gc_eq, hg, hc, add_zero]
    cases i with
    | zero =>
      simpa only [add_zero, mul_zero, Nat.shiftRight_zero] using And.intro hp hb
    | succ i =>
      have hc' : Nat.count Nat.Prime (w % 65536 + 1) = c+1 := by
        rw [Nat.count_succ, hb, if_pos hp]
      rw [show c + i.succ = c+1+i by omega, show 16*i.succ = 16+16*i by omega, Nat.shiftRight_add]
      exact ih _ _ _ hc' ht i (by omega)


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/566e44db96f05f9ab94bb3b38607484152261ef8/proofs/oeis-a233150.R1.H1.R1.H2.R1.H1.lean (via LTS Wiki)
-- Credit: @loris-olsem (PR #383746) for mp, mp_eq, Row, good, valid and their
-- soundness lemmas. Adapted to eighteen base-256 digits and the rank table's small-prime check.
def mp (n a e : ℕ) : ℕ → ℕ
| 0 => 1
| k+1 => ((mp n a (e/256) k)^256 * a^(e%256)) % n

theorem mp_eq (n a e k : ℕ) : e < 256 ^ k → (mp n a e k : ZMod n) = (a : ZMod n) ^ e := by
 induction k generalizing e with
 | zero =>
   intro h
   have he : e = 0 := by omega
   simp [mp,he]
 | succ k ih =>
   intro h
   rw [pow_succ] at h
   rw [mp, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, ih (e/256) (by omega), Nat.cast_pow, ← pow_mul, ← pow_add]
   congr 1
   omega

abbrev Row := ℕ × ℕ × List ℕ

private def known (l : List Row) (q : ℕ) : Bool :=
  if q < 1000000 then pc q else l.any fun r => decide (r.1 = q)

private theorem known_ok {l : List Row} (hl : ∀ r ∈ l, Nat.Prime r.1)
    {q : ℕ} (h : known l q = true) : q.Prime := by
  unfold known at h
  split at h
  · exact (pc_iff q).mp h
  simp only [List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨r, hr, rfl⟩ := h
  exact hl r hr

def good (l : List Row) (n a : ℕ) (f : List ℕ) : Bool :=
 decide (1 < n) && decide (n < 256^18) && decide (f.prod = n-1) && decide (mp n a (n-1) 18 = 1) &&
 f.all fun q => known l q && decide (mp n a ((n-1)/q) 18 % n ≠ 1)

theorem good_ok {l : List Row} (hl : ∀ r ∈ l, Nat.Prime r.1) {n a : ℕ} {f : List ℕ} (h : good l n a f = true) : n.Prime := by
 simp only [good, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
 obtain ⟨⟨⟨⟨hn,hb⟩,hf⟩,ha⟩,hall⟩ := h
 apply lucas_primality n (a : ZMod n)
 · rw [← mp_eq n a (n-1) 18 (by omega), ha, Nat.cast_one]
 intro q hq hd
 rw [← hf] at hd
 have hm : q ∈ f := by
   clear hf ha
   induction f with
   | nil => simp [hq.ne_one] at hd
   | cons b bs ih =>
     rw [List.prod_cons, hq.dvd_mul] at hd
     rcases hd with d|d
     · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq (known_ok hl (hall b (by simp)).1)).mp d))
     · exact List.mem_cons.mpr (.inr (ih (fun x hx => hall x (by simp [hx])) d))
 have ht := (hall q hm).2
 rw [← mp_eq n a ((n-1)/q) 18 (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
 intro he
 haveI : NeZero n := ⟨by omega⟩
 apply ht
 simpa only [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hn] using congrArg ZMod.val he

def valid : List Row → Bool
| [] => true
| (n,a,f)::l => good l n a f && valid l

theorem valid_ok (l : List Row) (h : valid l = true) : ∀ r ∈ l, Nat.Prime r.1 := by
 induction l with
 | nil => simp
 | cons r l ih =>
   obtain ⟨n,a,f⟩ := r
   rw [valid, Bool.and_eq_true] at h
   intro r hr
   rcases List.mem_cons.mp hr with rfl|hr
   · exact good_ok (ih h.2) h.1
   · exact ih h.2 r hr

private def db : List Row := [
  (11150372599265311570767859136324180752991497, 7, [2, 2, 2, 3, 17417, 955087730419, 180511773017, 154723395796969]),
  (332306998946228968225951765070091647, 5, [2, 13, 1049, 10909, 23431, 47666678043548820934201]),
  (324518553658426726783156020578639, 7, [2, 941, 172432812783436092870964941859]),
  (40564819207303340847894502573729, 19, [2, 2, 2, 2, 2, 3, 83, 576287, 37433358409, 235994892587]),
  (172432812783436092870964941859, 3, [2, 3, 23, 127, 437953729, 22465126929235427]),
  (47666678043548820934201, 7, [2, 2, 2, 3, 5, 5, 47, 101, 16735720119215231]),
  (2361183241434822611299, 2, [2, 3, 3, 28771508489, 4559262049]),
  (73786976294838210203, 2, [2, 8170769377, 4515301613]),
  (18446744073709557863, 5, [2, 31, 13469, 22089845587729]),
  (2305843009213699759, 6, [2, 3, 11, 593, 124987, 471374693]),
  (22465126929235427, 2, [2, 281, 1254049, 31875577]),
  (18014398509484697, 3, [2, 2, 2, 11, 31, 31, 9587, 22219331]),
  (16735720119215231, 31, [2, 5, 7, 37, 216173, 29891189]),
  (154723395796969, 7, [2, 2, 2, 3, 6446808158207]),
  (35184372094423, 5, [2, 3, 3, 3, 787, 827906539]),
  (22089845587729, 11, [2, 2, 2, 2, 3, 717113, 641747]),
  (8796093027991, 11, [2, 3, 5, 293203100933]),
  (8796093026701, 2, [2, 2, 3, 5, 5, 7, 151, 163, 170179]),
  (8796093024517, 2, [2, 2, 3, 7, 104715393149]),
  (6446808158207, 5, [2, 13, 91577, 2707603]),
  (2199023260243, 3, [2, 3, 17, 113, 1321, 144427]),
  (1099511630663, 5, [2, 1487, 369708013]),
  (955087730419, 2, [2, 3, 383, 415616941]),
  (549755818237, 2, [2, 2, 3, 3, 149, 102489899]),
  (293203100933, 2, [2, 2, 7, 61, 171664579]),
  (235994892587, 2, [2, 373, 316347041]),
  (180511773017, 3, [2, 2, 2, 37, 37, 16482083]),
  (137438960251, 2, [2, 3, 5, 5, 5, 3319, 55213]),
  (104715393149, 2, [2, 2, 31, 59, 14313203]),
  (37433358409, 7, [2, 2, 2, 3, 26423, 59029]),
  (34359743167, 6, [2, 3, 7, 17431, 46933]),
  (28771508489, 3, [2, 2, 2, 271, 3307, 4013]),
  (8170769377, 19, [2, 2, 2, 2, 2, 3, 3, 3, 3, 7, 11, 40939]),
  (4559262049, 21, [2, 2, 2, 2, 2, 3, 3, 11, 1439161]),
  (4515301613, 2, [2, 2, 127, 8888389]),
  (2147490217, 10, [2, 2, 2, 3, 3, 29826253]),
  (2147487571, 3, [2, 3, 3, 5, 23860973]),
  (2147486557, 6, [2, 2, 3, 83, 2156111]),
  (1073749463, 5, [2, 536874731]),
  (827906539, 2, [2, 3, 67, 2059469]),
  (536874731, 6, [2, 5, 7, 163, 211, 223]),
  (471374693, 2, [2, 2, 117843673]),
  (437953729, 13, [2, 2, 2, 2, 2, 2, 3, 17, 134177]),
  (415616941, 6, [2, 2, 3, 3, 3, 5, 769661]),
  (369708013, 6, [2, 2, 3, 3, 10269667]),
  (316347041, 3, [2, 2, 2, 2, 2, 5, 37, 53437]),
  (171664579, 2, [2, 3, 3, 487, 19583]),
  (134220637, 2, [2, 2, 3, 3, 11, 19, 17839]),
  (117843673, 5, [2, 2, 2, 3, 1753, 2801]),
  (102489899, 2, [2, 7, 43, 170249]),
  (67113923, 2, [2, 33556961]),
  (67113587, 2, [2, 17, 19, 23, 4517]),
  (67111151, 7, [2, 5, 5, 1342223]),
  (33557131, 10, [2, 3, 3, 5, 179, 2083]),
  (33556961, 3, [2, 2, 2, 2, 2, 5, 131, 1601]),
  (33556429, 2, [2, 2, 3, 3, 151, 6173]),
  (31875577, 5, [2, 2, 2, 3, 59, 22511]),
  (29891189, 2, [2, 2, 149, 50153]),
  (29826253, 2, [2, 2, 3, 3, 3, 277, 997]),
  (23860973, 2, [2, 2, 109, 54727]),
  (22219331, 2, [2, 5, 7, 317419]),
  (16784513, 3, [2, 2, 2, 2, 2, 2, 2, 131129]),
  (16780523, 2, [2, 11, 11, 69341]),
  (16482083, 2, [2, 19, 41, 71, 149]),
  (14313203, 2, [2, 7156601]),
  (10269667, 3, [2, 3, 3, 3, 3, 3, 11, 17, 113]),
  (8888389, 2, [2, 2, 3, 409, 1811]),
  (8395441, 7, [2, 2, 2, 2, 3, 5, 34981]),
  (7156601, 3, [2, 2, 2, 5, 5, 11, 3253]),
  (4201013, 2, [2, 2, 1050253]),
  (4199711, 17, [2, 5, 461, 911]),
  (4197887, 5, [2, 7, 11, 27259]),
  (4196981, 2, [2, 2, 5, 173, 1213]),
  (4196237, 2, [2, 2, 11, 95369]),
  (2707603, 5, [2, 3, 31, 14557]),
  (2156111, 29, [2, 5, 11, 17, 1153]),
  (2104021, 6, [2, 2, 3, 3, 5, 11689]),
  (2102593, 7, [2, 2, 2, 2, 2, 2, 3, 47, 233]),
  (2102431, 3, [2, 3, 5, 11, 23, 277]),
  (2100409, 7, [2, 2, 2, 3, 87517]),
  (2100079, 6, [2, 3, 3, 17, 6863]),
  (2059469, 2, [2, 2, 514867]),
  (1439161, 21, [2, 2, 2, 3, 5, 67, 179]),
  (1342223, 10, [2, 7, 95873]),
  (1254049, 14, [2, 2, 2, 2, 2, 3, 13063]),
  (1055567, 5, [2, 139, 3797]),
  (1053989, 2, [2, 2, 13, 20269]),
  (1053407, 5, [2, 526703]),
  (1050253, 5, [2, 2, 3, 7, 12503])]

private theorem db_ok : valid db = true := by decide +kernel

private def table : ℕ := 0x1eef1ee31edd1ecb1ec71ec51ec11ebb1ead1ea11e951e8f1e891e711e6d1e4f1e4d1e491e3d1e2f1e2b1e251e171e131e0b1e071e011df91df51de11ddb1dd71dc51db71db31da71da51d9f1d991d951d891d871d7d1d7b1d751d711d691d631d5d1d531d4b1d411d3f1d391d351d231d211d1b1d091cf91cf31ce11cc91cb71cb51ca51ca31c991c8d1c8b1c811c731c551c4f1c4b1c451c3d1c331c2d1c2b1c271c191c131c091bf71bef1bd91bd71bd11bc51bbf1ba71b9d1b911b831b7f1b731b6b1b651b591b551b4f1b471b411b3b1b371b311b2f1b251b231b051aff1afb1af31ae31ad71ad51acf1ac91ab91ab11aad1aab1aa71a931a891a871a7d1a7b1a6b1a691a511a4d1a3f1a351a2f1a2d1a231a211a171a111a051a0319fd19ed19db19cf19c719b519b119ab19a919a319991997199319811979195b19511949194519331931191b191518fd18f518eb18e518df18d918d718d118c718c118b918b318ad18a7189d189b188f1885187f187d1877187118671855184d18491843183b18371835181d1813180717ff17f517f317e917e117d517cb17c917bf17b917b317a5179f179b1795178d177b17771763175d1741173317271723170f170916f916f716ed16eb16e516e116db16d916d316cf16c316bd16b516af16a9169f169716931675166f166d16691655164f1645163d163916331625161b161916151613160f1609160715f715d715cd15c515c115bb15b5159b15971591158f1583157f157d156b15671565155f154915431541153d1537152b15291525151f15171511150b150514e714e314d514cb14bd14b714b114a1149f1499148d14751471146f146b1459144d1445143b1433142f1421141b13ff13f913f313ed13eb13df13d913d513c313bb13af139f139d13931391138b13871381137b136d13691367135d1357134f1349134513431337132d13271319130d130712fd12df12d112cd12c112bf12b912b512b312af1297128f127d127912731271125f12531247124112371231122b12291223121f121d120d11fb11f511ef11e711d711d111c511c311ab11a711a511a1119b118d11831181116f11691163115f1159114711451139112d11271115110b110510fd10f310f110e710c910c110bb10b110af10a510a3109d1093109110871085107b1079107310691051103f103d1039102b10251021101f100f10030ffd0ffb0fef0fe90fd90fd30fd10fbb0fb50fb30fad0fa70fa30fa10f950f7f0f6b0f670f5b0f590f530f4f0f4d0f470f430f310f290f250f170f0d0f0b0f070ef90eef0eed0edb0ed50ed10ec30eb90eb70eb10e9b0e950e8f0e870e7d0e750e710e6b0e5d0e590e570e4b0e3b0e350e2f0e270e210e1d0e170e090dff0dfd0df30de70de50ddb0dd50dd30dcd0dc90dc70dbd0db70dab0da30d8d0d8b0d870d850d810d790d690d550d4f0d3f0d3d0d2d0d2b0d210d1f0d130d0f0d030d010cfb0cf70cf10ceb0ce50ce30cc70cbb0cb90cb50cb30c9d0c950c910c890c830c770c730c6d0c610c5f0c5b0c410c310c2f0c250c110c0b0c070bfb0bf50be90be10bdd0bcf0bcb0bc30bb90bb70b9b0b990b930b8d0b890b7b0b6f0b650b5d0b570b510b470b3f0b2d0b290b230b1b0b150b110b030af30af10aed0ae70ae50ad90acf0ac10abd0ab50aab0aa90a9f0a990a970a930a8b0a850a810a7f0a7b0a750a6f0a670a630a610a570a490a3d0a390a310a210a1f0a1309fd09f709f509ef09eb09e309d909c709ad09a909a3099b098f0989098509770971096b095f09590955094f094d094909430935092f092b09250923091d0907090508f908f508ef08e908e108dd08db08cb08c308bf08bd08ad08a5089f089b088308710869085f085d0859085308510841083f083308290827082308210815080f080507f707ed07eb07e107db07d307cf07cd07c907c307bb07b5079f079d078d078b07790773076d0761075707550751074f074b074507370727071f0713070906fd06fb06f706f106df06d906d306cd06c506bb06b906ad06a306a1069d06850683067f06790665065b06550653064d064906470641063d062f062b0623061f06170611060d060705fb05f305e705db05d505d105cf05cb05c905bf05b305ad05ab05a7059f059905950593058f058105770565055d05570551052f05290527051b051705150511050b0509050304ff04fd04eb04e104d504cf04cd04c704c104bd04b104a904a3049d0493048b0481047f04690463045d0455044f044904450443043f042d04270425041b0419040f0409040703fd03fb03f503f103e503df03d703d103cb03c703b903b303ad03a903a10397038f038b037703730371036d035f035b035903550347033d033b03370335032b0329031d03130305030102f902f502ef02e702e302dd02d702cf02c502bd02b302ab02a502a102950293028d0287028302810277026b02690265025f025902570251024b0241023b02390233022d0223021d020b020901fd01f701f301eb01e701df01d301cf01cd01c901c101bb01b701b101af01a501a301990191018d0185017f017b0175016f01670161015d015b0151014b013d0139013701330125011b01190115010f010d0107010100fb00f100ef00e900e500e300df00d300c700c500c100bf00b500b300ad00a700a3009d00970095008b00890083007f0071006d006b00670065006100590053004f004900470043003d003b0035002f002b00290025001f001d001700130011000d000b0007000500030002

private theorem ranks : chain 1000 0 table = true := by decide +kernel

private def atRank (i : ℕ) : ℕ := (table >>> (16*i)) % 65536

private lemma rank_spec (i : ℕ) (hi : i < 1000) :
    (atRank i).Prime ∧ Nat.count Nat.Prime (atRank i) = i := by
  simpa only [zero_add, atRank] using
    chain_sound 1000 0 table 0 (Nat.count_zero Nat.Prime) ranks i hi

private def rows : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f+1, n, w =>
    let k := w % 256
    let p := atRank (n-1-k)
    decide (1 ≤ k ∧ k ≤ 143 ∧ k < n ∧ 7 ≤ p) &&
      known db (2^k+p) && rows f (n+1) (w >>> 8)

def HasWitness (n : ℕ) : Prop :=
  ∃ p k : ℕ, p.Prime ∧ 7 ≤ p ∧ 0 < k ∧ k ≤ 143 ∧
    Nat.count Nat.Prime p + 1 + k = n ∧ (2^k + p).Prime

private lemma sound (f a w : ℕ) (h : rows f a w = true)
    (n : ℕ) (lo : a ≤ n) (hi : n < a+f) (hn : n ≤ 1000) : HasWitness n := by
  induction f generalizing a w with
  | zero => omega
  | succ f ih =>
    simp only [rows, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hk, hbound, hkn, hp⟩, hsum⟩, ht⟩ := h
    by_cases hna : a = n
    · subst a
      obtain ⟨hpr, hr⟩ := rank_spec (n-1-w%256) (by omega)
      exact ⟨_, _, hpr, hp, hk, hbound, by rw [hr]; omega,
             known_ok (valid_ok db db_ok) hsum⟩
    · exact ih _ _ ht (by omega) (by omega)

theorem interval : ∀ n, 307 ≤ n → n ≤ 1000 → HasWitness n := by
  intro n lo hi
  have check : rows 694 307 0x061e0204010a0d0906060a05020b04010b0e020509020c020306020905020d04020c0301040210050103010209041803060603010206030106070c070d04110107010809010e090402030408030501040614030a0703010608061025040203150417020309040402030501080107020a1607030110030d021f010a0640010e01100102040c0306010401060e0301080a030710020303010405010376070305020e0e010903040709100303010d03050b043d070a01090303010b09030602030d020d010f03072b0501050e0604010506080402030a07020b062d0407020408090a010301020303010205030d0406030b0207030501040b03050205080408010401030d0115030e02071614020304010209010203010f03150106070501030509100607020e070904091a03010906020e0109030a0305020607120705030701230203040a47290103010214050b020401031a05020f0105050b04062b0a04020c030102050103070c02030b010604042706030301020a01090c03070a060a050102040105080d0501040402050e0501060b0409030e090b0103040b12420103010507010501030106071f0e010509020c010503070106090305010303010502060107040213030102030102030b020f040701120709010702050603011608030803050212050204010806030a040205060812010e040103030102040110030c1809010a010712041504120106010401020803010205060309010c6c01070128020f040e021f0536011b0513011504020d11030b020d020c050b01030107020909030f040c030819020305090207081601030f01070802060c040103060105060204010b0307022b010407020607070107030301021206690802031a070a020e0f060d0402030501078f0402030301060401020d030c02090108020501070b020a03190405010305010e010416010b010806070a040103 = true := by decide +kernel
  exact sound _ _ _ check n lo (by omega) hi

end PowerIndex

theorem OMA.solution : OMA.R_oeis_a233150_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _ _ _ _
  obtain ⟨p,k,hp,h7,hk,_,he,hpr⟩ := PowerIndex.interval n lo (by omega)
  exact ⟨p, hp, h7, by omega, by rwa [show n-1-Nat.count Nat.Prime p = k by omega]⟩
