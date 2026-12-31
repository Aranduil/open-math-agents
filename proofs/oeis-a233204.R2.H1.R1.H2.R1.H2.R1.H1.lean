import OMAReductions.R_oeis_a233204_R2_H1_R1_H2_R1_H2_R1

-- Credit: @cubeysoft
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3269ce8448cfd6d25a361551d584e2e28e722e6e/proofs/oeis-a233204.R2.H1.R1.H2.R1.H1.lean
-- Credit: @PythonProgrammer77
-- Zhi-Wei Sun, OEIS A233204, https://oeis.org/A233204
-- Earlier rank and Lucas checks: https://github.com/lefttosolve2/open-math-agents/pull/401694.
-- Restrict the packed witnesses to 607 through 1212 and retain their Lucas dependencies.
-- The checked exponent bound improves to 29 when the predecessor prime is 1 modulo 5,
-- and 51 suffices on the entire interval.

namespace PrimeTimesPower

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
-- soundness lemmas. Adapted to twenty-two base-256 digits and the rank table's small-prime check.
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
 decide (1 < n) && decide (n < 256^22) && decide (f.prod = n-1) && decide (mp n a (n-1) 22 = 1) &&
 f.all fun q => known l q && decide (mp n a ((n-1)/q) 22 % n ≠ 1)

theorem good_ok {l : List Row} (hl : ∀ r ∈ l, Nat.Prime r.1) {n a : ℕ} {f : List ℕ} (h : good l n a f = true) : n.Prime := by
 simp only [good, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
 obtain ⟨⟨⟨⟨hn,hb⟩,hf⟩,ha⟩,hall⟩ := h
 apply lucas_primality n (a : ZMod n)
 · rw [← mp_eq n a (n-1) 22 (by omega), ha, Nat.cast_one]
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
 rw [← mp_eq n a ((n-1)/q) 22 (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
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
  (19710003769186975747, 19, [2, 3, 103, 24841, 1283893964917]),
  (106942898964004867, 2, [2, 3, 3, 3, 7, 97, 2916677547701]),
  (794259712114691, 2, [2, 5, 101, 15493, 50758133]),
  (164480067567619, 2, [2, 3, 11, 47, 79, 709, 946669]),
  (74792560492547, 2, [2, 13, 606967, 4739363]),
  (5056787120131, 10, [2, 3, 3, 5, 17, 3305089621]),
  (3051037392899, 2, [2, 11, 29, 269, 17777659]),
  (2916677547701, 3, [2, 2, 5, 5, 7, 47, 193, 459341]),
  (1283893964917, 5, [2, 2, 3, 106991163743]),
  (548346527747, 2, [2, 393191, 697303]),
  (381782327299, 2, [2, 3, 619, 102795457]),
  (321250131971, 2, [2, 5, 197063, 163019]),
  (156799860739, 7, [2, 3, 37, 706305679]),
  (106991163743, 5, [2, 53495581871]),
  (74599890947, 2, [2, 7, 7, 1471, 517487]),
  (53495581871, 7, [2, 5, 73, 653, 112223]),
  (44736446467, 13, [2, 3, 3, 19, 6959, 18797]),
  (36360421379, 2, [2, 23, 83, 9523421]),
  (26671579139, 2, [2, 9137, 1459537]),
  (9090105347, 2, [2, 7, 7, 92756177]),
  (8335130627, 2, [2, 71, 149, 393947]),
  (7028604931, 2, [2, 3, 5, 234286831]),
  (4719116291, 2, [2, 5, 7, 53, 1271999]),
  (3305089621, 2, [2, 2, 3, 3, 5, 7, 2623087]),
  (3224895491, 2, [2, 5, 322489549]),
  (2322857987, 2, [2, 3169, 366497]),
  (1215954947, 2, [2, 43, 71, 97, 2053]),
  (948568067, 2, [2, 9619, 49307]),
  (832700419, 2, [2, 3, 11, 23, 43, 12757]),
  (706305679, 7, [2, 3, 13, 9055201]),
  (591527939, 2, [2, 23, 12859303]),
  (586612739, 2, [2, 67, 97, 45131]),
  (551747587, 14, [2, 3, 13, 59, 113, 1061]),
  (430637059, 2, [2, 3, 3, 31, 79, 9769]),
  (349503491, 2, [2, 5, 7, 67, 74521]),
  (322489549, 2, [2, 2, 3, 3, 263, 34061]),
  (301563907, 3, [2, 3, 7, 7180093]),
  (293306371, 3, [2, 3, 5, 7, 1396697]),
  (234286831, 7, [2, 3, 3, 3, 3, 5, 289243]),
  (219578371, 2, [2, 3, 5, 11, 41, 16229]),
  (207192067, 2, [2, 3, 29, 173, 6883]),
  (192249859, 2, [2, 3, 32041643]),
  (150634499, 6, [2, 7, 23, 61, 7669]),
  (141377539, 2, [2, 3, 1109, 21247]),
  (129089539, 3, [2, 3, 3, 3, 3, 796849]),
  (128892931, 2, [2, 3, 5, 41, 43, 2437]),
  (105693187, 2, [2, 3, 521, 33811]),
  (104185859, 2, [2, 7, 7, 37, 59, 487]),
  (102795457, 15, [2, 2, 2, 2, 2, 2, 3, 43, 12451]),
  (92756177, 3, [2, 2, 2, 2, 19, 305119]),
  (89276419, 2, [2, 3, 3, 3, 3, 7, 11, 17, 421]),
  (84328451, 2, [2, 5, 5, 1686569]),
  (74571779, 2, [2, 37285889]),
  (71704579, 2, [2, 3, 11, 1086433]),
  (62283779, 2, [2, 1307, 23827]),
  (50758133, 2, [2, 2, 79, 160627]),
  (41836547, 2, [2, 31, 59, 11437]),
  (38526979, 12, [2, 3, 7, 23, 39883]),
  (37679107, 5, [2, 3, 17, 23, 16061]),
  (37285889, 3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 9103]),
  (36712451, 2, [2, 5, 5, 257, 2857]),
  (36294659, 2, [2, 18147329]),
  (33468419, 2, [2, 47, 463, 769]),
  (32041643, 2, [2, 1283, 12487]),
  (31428611, 2, [2, 5, 3142861]),
  (27693059, 2, [2, 23, 47, 12809]),
  (24621059, 7, [2, 7, 11, 29, 37, 149]),
  (20893699, 2, [2, 3, 3, 7, 7, 23689]),
  (19933187, 5, [2, 7, 13, 31, 3533]),
  (19818499, 10, [2, 3, 7, 17, 41, 677]),
  (19191811, 7, [2, 3, 5, 11, 11, 17, 311]),
  (18362371, 10, [2, 3, 5, 13, 197, 239]),
  (18147329, 3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 8861]),
  (17777659, 2, [2, 3, 2962943]),
  (16369667, 2, [2, 73, 112121]),
  (16283651, 2, [2, 5, 5, 325673]),
  (14546947, 7, [2, 3, 2424491]),
  (14145539, 2, [2, 11, 19, 43, 787]),
  (13797379, 2, [2, 3, 3, 3, 3, 7, 23, 23, 23]),
  (12859303, 3, [2, 3, 2143217]),
  (9523421, 2, [2, 2, 5, 83, 5737]),
  (9127939, 2, [2, 3, 1521323]),
  (9055201, 38, [2, 2, 2, 2, 2, 3, 5, 5, 7, 7, 7, 11]),
  (7180093, 2, [2, 2, 3, 3, 199447]),
  (7158787, 2, [2, 3, 1193131]),
  (6009859, 2, [2, 3, 3, 59, 5659]),
  (5997571, 3, [2, 3, 5, 31, 6449]),
  (5960707, 2, [2, 3, 993451]),
  (5479427, 2, [2, 2739713]),
  (5475331, 2, [2, 3, 3, 3, 5, 7, 2897]),
  (5049347, 2, [2, 2524673]),
  (4932611, 2, [2, 5, 29, 73, 233]),
  (4888067, 2, [2, 29, 71, 1187]),
  (4883971, 11, [2, 3, 5, 7, 13, 1789]),
  (4850179, 10, [2, 3, 808363]),
  (4811267, 2, [2, 2405633]),
  (4739363, 2, [2, 17, 139393]),
  (4473347, 2, [2, 17, 41, 3209]),
  (4461059, 2, [2, 7, 7, 7, 7, 929]),
  (4115971, 3, [2, 3, 3, 5, 19, 29, 83]),
  (4030979, 2, [2, 7, 83, 3469]),
  (3941891, 2, [2, 5, 47, 8387]),
  (3613187, 2, [2, 991, 1823]),
  (3524099, 2, [2, 1762049]),
  (3352067, 2, [2, 23, 72871]),
  (3240451, 3, [2, 3, 3, 5, 5, 19, 379]),
  (3142861, 2, [2, 2, 3, 5, 7, 7, 1069]),
  (3022339, 3, [2, 3, 11, 11, 23, 181]),
  (2962943, 5, [2, 1021, 1451]),
  (2940419, 2, [2, 13, 113093]),
  (2739713, 3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 5351]),
  (2623087, 5, [2, 3, 3, 43, 3389]),
  (2556419, 2, [2, 1278209]),
  (2553347, 2, [2, 31, 41183]),
  (2537987, 2, [2, 11, 115363]),
  (2524673, 3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 4931]),
  (2465539, 2, [2, 3, 163, 2521]),
  (2424491, 2, [2, 5, 242449]),
  (2414851, 3, [2, 3, 5, 5, 17, 947]),
  (2405633, 3, [2, 2, 2, 2, 2, 2, 2, 2, 9397]),
  (2345219, 2, [2, 17, 23, 2999]),
  (2312707, 2, [2, 3, 11, 67, 523]),
  (2291459, 2, [2, 13, 31, 2843]),
  (2185987, 2, [2, 3, 11, 11, 3011]),
  (2143217, 5, [2, 2, 2, 2, 29, 31, 149]),
  (2015491, 3, [2, 3, 5, 23, 23, 127]),
  (2004227, 2, [2, 7, 143159]),
  (1897219, 2, [2, 3, 3, 105401]),
  (1854211, 2, [2, 3, 5, 19, 3253]),
  (1832707, 2, [2, 3, 3, 3, 3, 3, 3, 3, 419]),
  (1830659, 2, [2, 353, 2593]),
  (1762049, 3, [2, 2, 2, 2, 2, 2, 2, 2, 6883]),
  (1686569, 3, [2, 2, 2, 13, 16217]),
  (1626371, 2, [2, 5, 103, 1579]),
  (1521323, 2, [2, 11, 69151]),
  (1497347, 2, [2, 23, 43, 757]),
  (1459537, 5, [2, 2, 2, 2, 3, 13, 2339]),
  (1454851, 2, [2, 3, 3, 5, 5, 53, 61]),
  (1396697, 3, [2, 2, 2, 7, 7, 7, 509]),
  (1357571, 2, [2, 5, 135757]),
  (1349891, 2, [2, 5, 134989]),
  (1285891, 2, [2, 3, 5, 42863]),
  (1278209, 3, [2, 2, 2, 2, 2, 2, 2, 2, 4993]),
  (1271999, 14, [2, 7, 13, 29, 241]),
  (1256707, 3, [2, 3, 3, 11, 11, 577]),
  (1193131, 3, [2, 3, 3, 3, 3, 3, 5, 491]),
  (1157251, 3, [2, 3, 5, 5, 5, 1543]),
  (1131139, 3, [2, 3, 3, 3, 20947]),
  (1086433, 5, [2, 2, 2, 2, 2, 3, 11317]),
  (1061251, 2, [2, 3, 5, 5, 5, 5, 283]),
  (1053827, 2, [2, 526913]),
  (1038211, 3, [2, 3, 5, 34607])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem db_ok : valid db = true := by decide +kernel

private def table : ℕ := 0x266526592653264b263f263b2635262926272615260f260b260525f925f725e125d925cf25cd25bd25b125ab259f259d25972593258d25812573254f254b2543253d25312527251925132507250124fb24f724f524df24dd24d924d724cd24cb24c524bb24b524af24a1249b2485247f247d2479246b2467245f244d24432441243d242924192417240b240523f923f323ef23e323dd23d523c923c523bf23b123ad23a72395238f2383236b2363235923532351234523352333232f23292327230b2309230322f722ed22e522e122db22bd22b722a3229f229d229122872285227f2275227322672263224f224b22392231222b22252221221b220f2209220321fb21f521f121e921e521dd21d721c721c121b521b321af21a1219721952185217d2173215f215b2159214f2149214121352113210d20ff20fb20ef20ed20e720e320c520c320b920b120ab20a12089207d2077206920652063205f2051204d20472033202d20292027201d201b20111fff1ff31feb1fe71fe11fd31fbb1fb51faf1fa51f9d1f991f971f911f851f7b1f751f671f511f4b1f491f391f1b1f0f1f0d1f011efd1ef71eef1ee31edd1ecb1ec71ec51ec11ebb1ead1ea11e951e8f1e891e711e6d1e4f1e4d1e491e3d1e2f1e2b1e251e171e131e0b1e071e011df91df51de11ddb1dd71dc51db71db31da71da51d9f1d991d951d891d871d7d1d7b1d751d711d691d631d5d1d531d4b1d411d3f1d391d351d231d211d1b1d091cf91cf31ce11cc91cb71cb51ca51ca31c991c8d1c8b1c811c731c551c4f1c4b1c451c3d1c331c2d1c2b1c271c191c131c091bf71bef1bd91bd71bd11bc51bbf1ba71b9d1b911b831b7f1b731b6b1b651b591b551b4f1b471b411b3b1b371b311b2f1b251b231b051aff1afb1af31ae31ad71ad51acf1ac91ab91ab11aad1aab1aa71a931a891a871a7d1a7b1a6b1a691a511a4d1a3f1a351a2f1a2d1a231a211a171a111a051a0319fd19ed19db19cf19c719b519b119ab19a919a319991997199319811979195b19511949194519331931191b191518fd18f518eb18e518df18d918d718d118c718c118b918b318ad18a7189d189b188f1885187f187d1877187118671855184d18491843183b18371835181d1813180717ff17f517f317e917e117d517cb17c917bf17b917b317a5179f179b1795178d177b17771763175d1741173317271723170f170916f916f716ed16eb16e516e116db16d916d316cf16c316bd16b516af16a9169f169716931675166f166d16691655164f1645163d163916331625161b161916151613160f1609160715f715d715cd15c515c115bb15b5159b15971591158f1583157f157d156b15671565155f154915431541153d1537152b15291525151f15171511150b150514e714e314d514cb14bd14b714b114a1149f1499148d14751471146f146b1459144d1445143b1433142f1421141b13ff13f913f313ed13eb13df13d913d513c313bb13af139f139d13931391138b13871381137b136d13691367135d1357134f1349134513431337132d13271319130d130712fd12df12d112cd12c112bf12b912b512b312af1297128f127d127912731271125f12531247124112371231122b12291223121f121d120d11fb11f511ef11e711d711d111c511c311ab11a711a511a1119b118d11831181116f11691163115f1159114711451139112d11271115110b110510fd10f310f110e710c910c110bb10b110af10a510a3109d1093109110871085107b1079107310691051103f103d1039102b10251021101f100f10030ffd0ffb0fef0fe90fd90fd30fd10fbb0fb50fb30fad0fa70fa30fa10f950f7f0f6b0f670f5b0f590f530f4f0f4d0f470f430f310f290f250f170f0d0f0b0f070ef90eef0eed0edb0ed50ed10ec30eb90eb70eb10e9b0e950e8f0e870e7d0e750e710e6b0e5d0e590e570e4b0e3b0e350e2f0e270e210e1d0e170e090dff0dfd0df30de70de50ddb0dd50dd30dcd0dc90dc70dbd0db70dab0da30d8d0d8b0d870d850d810d790d690d550d4f0d3f0d3d0d2d0d2b0d210d1f0d130d0f0d030d010cfb0cf70cf10ceb0ce50ce30cc70cbb0cb90cb50cb30c9d0c950c910c890c830c770c730c6d0c610c5f0c5b0c410c310c2f0c250c110c0b0c070bfb0bf50be90be10bdd0bcf0bcb0bc30bb90bb70b9b0b990b930b8d0b890b7b0b6f0b650b5d0b570b510b470b3f0b2d0b290b230b1b0b150b110b030af30af10aed0ae70ae50ad90acf0ac10abd0ab50aab0aa90a9f0a990a970a930a8b0a850a810a7f0a7b0a750a6f0a670a630a610a570a490a3d0a390a310a210a1f0a1309fd09f709f509ef09eb09e309d909c709ad09a909a3099b098f0989098509770971096b095f09590955094f094d094909430935092f092b09250923091d0907090508f908f508ef08e908e108dd08db08cb08c308bf08bd08ad08a5089f089b088308710869085f085d0859085308510841083f083308290827082308210815080f080507f707ed07eb07e107db07d307cf07cd07c907c307bb07b5079f079d078d078b07790773076d0761075707550751074f074b074507370727071f0713070906fd06fb06f706f106df06d906d306cd06c506bb06b906ad06a306a1069d06850683067f06790665065b06550653064d064906470641063d062f062b0623061f06170611060d060705fb05f305e705db05d505d105cf05cb05c905bf05b305ad05ab05a7059f059905950593058f058105770565055d05570551052f05290527051b051705150511050b0509050304ff04fd04eb04e104d504cf04cd04c704c104bd04b104a904a3049d0493048b0481047f04690463045d0455044f044904450443043f042d04270425041b0419040f0409040703fd03fb03f503f103e503df03d703d103cb03c703b903b303ad03a903a10397038f038b037703730371036d035f035b035903550347033d033b03370335032b0329031d03130305030102f902f502ef02e702e302dd02d702cf02c502bd02b302ab02a502a102950293028d0287028302810277026b02690265025f025902570251024b0241023b02390233022d0223021d020b020901fd01f701f301eb01e701df01d301cf01cd01c901c101bb01b701b101af01a501a301990191018d0185017f017b0175016f01670161015d015b0151014b013d0139013701330125011b01190115010f010d0107010100fb00f100ef00e900e500e300df00d300c700c500c100bf00b500b300ad00a700a3009d00970095008b00890083007f0071006d006b00670065006100590053004f004900470043003d003b0035002f002b00290025001f001d001700130011000d000b0007000500030002

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem ranks : chain 1212 0 table = true := by decide +kernel

private def atRank (i : ℕ) : ℕ := (table >>> (16*i)) % 65536

private lemma rank_spec (i : ℕ) (hi : i < 1212) :
    (atRank i).Prime ∧ Nat.count Nat.Prime (atRank i) = i := by
  simpa only [zero_add, atRank] using
    chain_sound 1212 0 table 0 (Nat.count_zero Nat.Prime) ranks i hi


private theorem nth_eq (i : ℕ) (hi : i < 1212) :
    Nat.nth Nat.Prime i = atRank i := by
  obtain ⟨hp,hc⟩ := rank_spec i hi
  simpa only [hc] using Nat.nth_count hp

private def rows : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f+1, n, w =>
    let k := w % 256
    let p := atRank (n-k-1)
    decide (1 ≤ k ∧ k ≤ (if atRank (n-2) % 5 = 1 then 29 else 51) ∧ 2*k < n) &&
      known db (2^k*p+3) && rows f (n+1) (w >>> 8)

def HasWitness (n : ℕ) : Prop :=
  ∃ k m : ℕ, 0 < k ∧ k ≤ (if Nat.nth Nat.Prime (n-2) % 5 = 1 then 29 else 51) ∧ k < m ∧ k+m = n ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime

private lemma sound (f a w : ℕ) (h : rows f a w = true)
    (n : ℕ) (lo : a ≤ n) (hi : n < a+f) (hn : n ≤ 1212) : HasWitness n := by
  induction f generalizing a w with
  | zero => omega
  | succ f ih =>
    simp only [rows, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hk, hb, hm⟩, hsum⟩, ht⟩ := h
    by_cases hna : a = n
    · subst a
      rw [← nth_eq (n-2) (by omega)] at hb
      refine ⟨w%256,n-w%256,hk,hb,by omega,by omega,?_⟩
      rw [nth_eq _ (by omega)]
      exact known_ok (valid_ok db db_ok) hsum
    · exact ih _ _ ht (by omega) (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem interval (n : ℕ) (lo : 607 ≤ n) (hi : n ≤ 1212) : HasWitness n := by
  have check : rows 606 607 0x30b01040102010b010106010401080102041d01010909010604020304090101020202030802040206090b010403031102010201030103030f0404060c0304040103010108330d010303031302020301011707100f010c0105011208020221020c010404030306010701010d0601021602140901010906010105010e0404010101060502010205020201020805020305100203010606010201020401040402051a040201010701020205040207030c010301040204020102010702061401030309010b020b01060203060e04030e0201010908030105080103010105020101040201090c03020502040d0105010401070701030201020604060401060101050401010204010205020801030306011104050102060102080102030403030107010808060b01020401090505020102020a0506010107010301030b060302090101030202070502021401020c010b0f01030302040303020101010110040201060205040102010109030e0416050107020411030e0701020f2c0708010902020201040103030601051301010207010201010304010501010303010701010304020c0225010106010102030f0905040a01030a04031d081a0a02020102010101010903010206070506010802010204060401020101030302030702030701040e010201020217030604020102100102020a0a010402060108020204080603020103060e0501060d010c0202050301060204020202080104042309090402040901071a0a01010708030203020a031902010302070405010d010304070301040201050f0402030105060511040101030102090c0102020b01010701040301060102 = true := by decide +kernel
  exact sound _ _ _ check n lo (by omega) hi

end PrimeTimesPower

theorem OMA.solution : OMA.R_oeis_a233204_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _
  obtain ⟨k,m,hk,_,hm,he,hp⟩ := PrimeTimesPower.interval n (by omega) hi
  exact ⟨k,m,hk,hm,he,hp⟩
