import OMAReductions.R_mo_514705_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Step mo-514705.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3
-- Credit: @Aranduil

/-!
# Five active pairs with a common point

A window Q consists of the common point c and one endpoint of each
matched pair. Write x for its total signed count and z for the bit
indicating that both x and the signed count at c are negative. Only c
can be discounted by the opposite window.

Exchange a leaf i when Q itself is present and the trace omitting i
is sufficiently sparse. Its neighbour then has a large surplus.
This payment has multiplicity one. If two such exchanges reached the
same neighbour, the two original windows would intersect in four
points omitting the exchanged leaf, which is impossible. A separate
smaller payment, of multiplicity at most five, handles a missing facet.

* If some {c,j} is absent, every pair still showing a deficit has a
  central star opposite a window containing j. The latter must contain
  a member through c,j. Flipping the fixed matched pair of j separates
  c and j on the star side and leaves four hub edges. This supplies
  enough to offset the deficit. See Arena.move.
* If every {c,j} is present, let e and f count the edges on the five
  leaves on each side. The two adjusted contributions, doubled, are
  bounded below by price e f. This uses a local search split by the
  missing five-sets. The price can be negative only when one graph
  is complete and the other has s ≤ 2 edges. Use such a pair as the
  origin. Up to interchange there are 1, 5 and 10 positions with
  zero, one and two flips. For each pair of flips, certificate proves
  a linear inequality in the three prices and incidence corrections.
  The coefficients were found by a small integer linear program. Lean
  checks the inequalities on the finite ranges of degrees and verifies
  cancellation by summation in Arena.tax_zero. The resulting surplus
  pays for the origin by Arena.pivot.

All computations in the proof use kernel reduction. The negative-trace
classification and the flip lemmas are reused with credit below.
The initial restrictions involving the signs of the scores are unnecessary.
-/

namespace OMA.AllActive
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/374758 (via LTS Wiki)
-- Credit: @para1lel
-- Source: reductions/mo-514705.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/352637 (via LTS Wiki)
-- Credit: @bigdegenenergy
open Finset

/-- Popcount below 64, by table. -/
def pcT : ℕ := 45832594422234749298105850410103375650784739062395034443511311641156132086032
def pc (t : ℕ) : ℕ := Nat.land (Nat.shiftRight pcT (Nat.mul 4 t)) 15
def bt (M t : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight M t) 1) 1

/-- Adjoin all the sets `a ∩ t`. -/
def ins (vp vn : ℕ → ℕ) (t : ℕ) (k : List ℕ → ℕ → ℕ → ℕ → Bool) :
    List ℕ → List ℕ → ℕ → ℕ → ℕ → Bool
  | [], L, M, p, q => k L M p q
  | a :: as, L, M, p, q =>
    cond (bt M (Nat.land a t)) (ins vp vn t k as L M p q)
      (ins vp vn t k as (Nat.land a t :: L) (Nat.lor M (Nat.shiftLeft 1 (Nat.land a t)))
        (Nat.add p (vp (Nat.land a t))) (Nat.add q (vn (Nat.land a t))))

/-- Branch and bound over the families that are closed under intersection. -/
def srch (vp vn : ℕ → ℕ) (leaf : ℕ → Bool) :
    List ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, M, p, q, _ => cond (Nat.ble q p) true (leaf M)
  | t :: r, L, M, p, q, rn =>
    cond (Nat.ble (Nat.add q rn) p) true
      (cond (bt M t) (srch vp vn leaf r L M p q (Nat.sub rn (Nat.sub (vn t) (vp t))))
        (cond (srch vp vn leaf r L M p q (Nat.sub rn (Nat.sub (vn t) (vp t))))
          (ins vp vn t (fun L M p q => srch vp vn leaf r L M p q
              (Nat.sub rn (Nat.sub (vn t) (vp t))))
            (t :: L) L M p q) false))

/-- Start with a list of sets. -/
def initL (vp vn : ℕ → ℕ) (ok : ℕ → Bool) (k : List ℕ → ℕ → ℕ → ℕ → Bool) :
    List ℕ → List ℕ → ℕ → ℕ → ℕ → Bool
  | [], L, M, p, q => k L M p q
  | a :: as, L, M, p, q =>
    cond (ok a) (initL vp vn ok k as (a :: L) (Nat.lor M (Nat.shiftLeft 1 a))
      (Nat.add p (vp a)) (Nat.add q (vn a))) (initL vp vn ok k as L M p q)

def restL (vp vn : ℕ → ℕ) (ok : ℕ → Bool) (k : List ℕ → ℕ → Bool) :
    List ℕ → List ℕ → ℕ → Bool
  | [], r, rn => k r rn
  | a :: as, r, rn =>
    cond (ok a) (restL vp vn ok k as (a :: r) (Nat.add rn (Nat.sub (vn a) (vp a))))
      (restL vp vn ok k as r rn)

/-- The sets below 64, small sets first. -/
def ord : List ℕ := [0, 32, 16, 8, 4, 2, 1, 48, 40, 36, 34, 33, 24, 20, 18, 17, 12, 10, 9, 6, 5, 3, 56, 52, 50, 49, 44, 42, 41, 38, 37, 35, 28, 26, 25, 22, 21, 19, 14, 13, 11, 7, 60, 58, 57, 54, 53, 51, 46, 45, 43, 39, 30, 29, 27, 23, 15, 62, 61, 59, 55, 47, 31, 63]

def run (vp vn : ℕ → ℕ) (leaf ok0 ok1 : ℕ → Bool) (p0 q0 : ℕ) : Bool :=
  initL vp vn ok0 (fun L M p q => restL vp vn ok1 (fun r rn => srch vp vn leaf r L M p q rn) ord [] 0)
    ord [] 0 p0 q0

def tab : List ℕ := [
  18446462603027874071, 18446603331926294807, 18446462605175226647, 18374966859431739671,
  18410715272395686167, 18374966861562511127, 17361641481391112471, 17870283317111226647,
  17361641483285950967, 14757395259826700567, 16140901060200956183, 14757395261115190751,
  12297829383904755991, 13835058050987262231, 12297829384620583871, 18446744069414650135,
  18446744069431427351, 18446744069415698711, 18446744069432475927, 18446744069414912279,
  18446744069431689495, 18446744069415960855, 18446744069414781207, 18446744069431558423,
  18446744069415829783, 18446744069415043351, 18446744069414654231, 18446744069431431447,
  18446744069415702807, 18446744069414916375, 18446744069414785303, 18446744069414651159,
  18446744069431428375, 18446744069415699735, 18446744069414913303, 18446744069414782231,
  18446744069414655255, 18446744069414650647, 18446744069431427863, 18446744069415699223,
  18446744069414912791, 18446744069414781719, 18446744069414654743, 18446744069414651671,
  18446744069414650199, 18446744069431427415, 18446744069415698775, 18446744069414912343,
  18446744069414781271, 18446744069414654295, 18446744069414651223, 18446744069414650711,
  18446744069414650167, 18446744069431427383, 18446744069415698743, 18446744069414912311,
  18446744069414781239, 18446744069414654263, 18446744069414651191, 18446744069414650679,
  18446744069414650231, 18446744069414650143, 18446744069431427359, 18446744069415698719,
  18446744069414912287, 18446744069414781215, 18446744069414654239, 18446744069414651167,
  18446744069414650655, 18446744069414650207, 18446744069414650175, 18374686488244846871,
  18410433810303746327, 18374826126221639447, 17361376571850555671, 17870001855019286807,
  17361500747945079287, 14757170086717227287, 16140619598109016343, 14757254525774319071,
  12297641739646861591, 13834776588895322391, 12297688649279712191, 18446462607322710295,
  18446463706834338071, 18446462676042187031, 18446463775553814807, 18446462624502579479,
  18446463724014207255, 18446462693222056215, 18446462615912644887, 18446463715424272663,
  18446462684632121623, 18446462633092514071, 18446462607322714391, 18446463706834342167,
  18446462676042191127, 18446462624502583575, 18446462615912648983, 18446462607322711319,
  18446463706834339095, 18446462676042188055, 18446462624502580503, 18446462615912645911,
  18446462607322715415, 18446462607322710807, 18446463706834338583, 18446462676042187543,
  18446462624502579991, 18446462615912645399, 18446462607322714903, 18446462607322711831,
  18446462607322710359, 18446463706834338135, 18446462676042187095, 18446462624502579543,
  18446462615912644951, 18446462607322714455, 18446462607322711383, 18446462607322710871,
  18446462607322710327, 18446463706834338103, 18446462676042187063, 18446462624502579511,
  18446462615912644919, 18446462607322714423, 18446462607322711351, 18446462607322710839,
  18446462607322710391, 18446462607322710303, 18446463706834338079, 18446462676042187039,
  18446462624502579487, 18446462615912644895, 18446462607322714399, 18446462607322711327,
  18446462607322710815, 18446462607322710367, 18446462607322710335, 17294086460214997271,
  17798506111406571287, 17325612688414470647, 14699973491827002647, 16069123854496300823,
  14721366466243710431, 12249977910571674391, 13763280845282606871, 12261800589749103551,
  18374966863709994775, 18375248338686705431, 18374966932429471511, 18375248407406182167,
  18374966880889863959, 18375248355866574615, 18374966949609340695, 18374966872299929367,
  18375248347276640023, 18374966941019406103, 18374966889479798551, 18374966863711043351,
  18375248338687754007, 18374966932430520087, 18374966880890912535, 18374966872300977943,
  18374966863710256919, 18375248338686967575, 18374966932429733655, 18374966880890126103,
  18374966872300191511, 18374966863711305495, 18374966863710125847, 18375248338686836503,
  18374966932429602583, 18374966880889995031, 18374966872300060439, 18374966863711174423,
  18374966863710387991, 18374966863709994839, 18375248338686705495, 18374966932429471575,
  18374966880889864023, 18374966872299929431, 18374966863711043415, 18374966863710256983,
  18374966863710125911, 18374966863709994807, 18375248338686705463, 18374966932429471543,
  18374966880889863991, 18374966872299929399, 18374966863711043383, 18374966863710256951,
  18374966863710125879, 18374966863709994871, 18374966863709994783, 18375248338686705439,
  18374966932429471519, 18374966880889863967, 18374966872299929375, 18374966863711043359,
  18374966863710256927, 18374966863710125855, 18374966863709994847, 18374966863709994815,
  13889313189205754327, 15055798476219740663, 14180934510959250911, 11574427658387300791,
  12749955467006046711, 11721368634464644031, 17361641485433434615, 17361922960410145271,
  17361642584945062391, 17361924059921773047, 17361641502613303799, 17361922977590014455,
  17361642602124931575, 17361641494023369207, 17361922969000079863, 17361642593534996983,
  17361641511203238391, 17361641485450211831, 17361922960426922487, 17361642584961839607,
  17361641502630081015, 17361641494040146423, 17361641485433696759, 17361922960410407415,
  17361642584945324535, 17361641502613565943, 17361641494023631351, 17361641485450473975,
  17361641485433565687, 17361922960410276343, 17361642584945193463, 17361641502613434871,
  17361641494023500279, 17361641485450342903, 17361641485433827831, 17361641485433435639,
  17361922960410146295, 17361642584945063415, 17361641502613304823, 17361641494023370231,
  17361641485450212855, 17361641485433697783, 17361641485433566711, 17361641485433435127,
  17361922960410145783, 17361642584945062903, 17361641502613304311, 17361641494023369719,
  17361641485450212343, 17361641485433697271, 17361641485433566199, 17361641485433436151,
  17361641485433434623, 17361922960410145279, 17361642584945062399, 17361641502613303807,
  17361641494023369215, 17361641485450211839, 17361641485433696767, 17361641485433565695,
  17361641485433435647, 17361641485433435135, 9838263510273460639, 10145709244835286495,
  9991986377554373567, 14757395263262674399, 14757676738239385055, 14757396362774302175,
  14757677837751012831, 14757395331982151135, 14757676806958861791, 14757396431493778911,
  14757395271852608991, 14757676746829319647, 14757396371364236767, 14757395340572085727,
  14757395263279451615, 14757676738256162271, 14757396362791079391, 14757395331998928351,
  14757395271869386207, 14757395263263722975, 14757676738240433631, 14757396362775350751,
  14757395331983199711, 14757395271853657567, 14757395263280500191, 14757395263262805471,
  14757676738239516127, 14757396362774433247, 14757395331982282207, 14757395271852740063,
  14757395263279582687, 14757395263263854047, 14757395263262678495, 14757676738239389151,
  14757396362774306271, 14757395331982155231, 14757395271852613087, 14757395263279455711,
  14757395263263727071, 14757395263262809567, 14757395263262674911, 14757676738239385567,
  14757396362774302687, 14757395331982151647, 14757395271852609503, 14757395263279452127,
  14757395263263723487, 14757395263262805983, 14757395263262679007, 14757395263262674431,
  14757676738239385087, 14757396362774302207, 14757395331982151167, 14757395271852609023,
  14757395263279451647, 14757395263263723007, 14757395263262805503, 14757395263262678527,
  14757395263262674943, 12297829386768067519, 12298110861744778175, 12297830486279695295,
  12298111961256405951, 12297829455487544255, 12298110930464254911, 12297830554999172031,
  12297829403947936703, 12298110878924647359, 12297830503459564479, 12297829472667413439,
  12297829386784844735, 12298110861761555391, 12297830486296472511, 12297829455504321471,
  12297829403964713919, 12297829386769116095, 12298110861745826751, 12297830486280743871,
  12297829455488592831, 12297829403948985279, 12297829386785893311, 12297829386768329663,
  12298110861745040319, 12297830486279957439, 12297829455487806399, 12297829403948198847,
  12297829386785106879, 12297829386769378239, 12297829386768071615, 12298110861744782271,
  12297830486279699391, 12297829455487548351, 12297829403947940799, 12297829386784848831,
  12297829386769120191, 12297829386768333759, 12297829386768068543, 12298110861744779199,
  12297830486279696319, 12297829455487545279, 12297829403947937727, 12297829386784845759,
  12297829386769117119, 12297829386768330687, 12297829386768072639, 12297829386768067583,
  12298110861744778239, 12297830486279695359, 12297829455487544319, 12297829403947936767,
  12297829386784844799, 12297829386769116159, 12297829386768329727, 12297829386768071679,
  12297829386768068607]
/-- Number of members of `M` that contain `k`, and the size of `M`. -/
def inn (M k : ℕ) : ℕ := ord.foldr (fun s a => cond (bt M s) (Nat.add (Nat.land (Nat.shiftRight s k) 1) a) a) 0
def tot (M : ℕ) : ℕ := ord.foldr (fun s a => cond (bt M s) (Nat.succ a) a) 0
def ng (M k : ℕ) : Bool := Nat.blt (tot M) (Nat.mul 2 (inn M k))
def zm (M i : ℕ) : ℕ := (List.range i).foldr (fun k a => cond (ng M k) (Nat.add (Nat.shiftLeft 1 k) a) a) 0
def sin (M : ℕ) : ℕ := inn M 0 + inn M 1 + inn M 2 + inn M 3 + inn M 4 + inn M 5
def xx (M : ℕ) : ℕ := 6 * tot M + 6 - 2 * sin M
def tri (A : ℕ) (l : List ℕ) : ℕ := l.foldr (fun t a => cond (bt A t) (Nat.land t a) a) 63

open Finset

theorem land_lt {a t N : ℕ} (h : a < N) : Nat.land a t < N :=
  lt_of_le_of_lt (Nat.and_le_left (n := a) (m := t)) h

theorem bt_iff (M t : ℕ) : bt M t = M.testBit t := by
  have h1 : bt M t = Nat.beq ((M >>> t) &&& 1) 1 := rfl
  rw [h1, Nat.testBit, Nat.and_comm 1, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (M >>> t) with h | h <;> rw [h] <;> rfl

theorem bt_or (M c s : ℕ) :
    bt (Nat.lor M (Nat.shiftLeft 1 c)) s = true ↔ bt M s = true ∨ s = c := by
  rw [bt_iff, bt_iff]
  change ((M ||| 1 <<< c).testBit s) = true ↔ _
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
  rw [Bool.or_eq_true, decide_eq_true_iff, @eq_comm _ c s]

/-- The bookkeeping of the search. -/
structure St (vp vn : ℕ → ℕ) (p0 q0 : ℕ) (b : ℕ → Bool) (L : List ℕ) (M p q : ℕ) : Prop where
  mem : ∀ a ∈ L, a < 64 ∧ b a = true
  bit : ∀ s, bt M s = true ↔ s ∈ L
  nd : L.Nodup
  hp : p = p0 + (L.map vp).sum
  hq : q = q0 + (L.map vn).sum

theorem St.cons {vp vn p0 q0 b L M p q} (h : St vp vn p0 q0 b L M p q) {c : ℕ} (hc : c < 64)
    (hb : b c = true) (hn : ¬ bt M c = true) :
    St vp vn p0 q0 b (c :: L) (Nat.lor M (Nat.shiftLeft 1 c)) (Nat.add p (vp c)) (Nat.add q (vn c)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨hc, hb⟩
    · exact h.mem a ha
  · intro s
    rw [bt_or, h.bit, List.mem_cons, or_comm]
  · exact List.nodup_cons.mpr ⟨fun h' => hn ((h.bit c).mpr h'), h.nd⟩
  · have := h.hp
    simp only [List.map_cons, List.sum_cons, Nat.add_eq]
    omega
  · have := h.hq
    simp only [List.map_cons, List.sum_cons, Nat.add_eq]
    omega

theorem ins_sound {vp vn p0 q0 b} (hcl : ∀ s t, b s = true → b t = true → b (Nat.land s t) = true)
    {t : ℕ} (hbt : b t = true) {k} {C : Prop} {L0 : List ℕ}
    (hk : ∀ L M p q, L0 ⊆ L → k L M p q = true → St vp vn p0 q0 b L M p q → C) :
    ∀ as L M p q, (∀ a ∈ as, a < 64 ∧ b a = true) → L0 ⊆ L → ins vp vn t k as L M p q = true →
      St vp vn p0 q0 b L M p q → C := by
  intro as
  induction as with
  | nil => intro L M p q _ h0 h hS; exact hk L M p q h0 h hS
  | cons a as ih =>
    intro L M p q ha h0 h hS
    obtain ⟨h1, h2⟩ := ha a List.mem_cons_self
    have h3 : ∀ a ∈ as, a < 64 ∧ b a = true := fun x hx => ha x (List.mem_cons_of_mem _ hx)
    rw [ins] at h
    cases hc : bt M (Nat.land a t) with
    | true => rw [hc] at h; exact ih L M p q h3 h0 h hS
    | false =>
      rw [hc] at h
      exact ih _ _ _ _ h3 (fun x hx => List.mem_cons_of_mem _ (h0 hx)) h
        (hS.cons (land_lt h1) (hcl a t h2 hbt) (by rw [hc]; exact Bool.false_ne_true))

/-- The members of `t :: L` contain `t` itself after the insertion. -/
theorem ins_mem {vp vn p0 q0 b} (hcl : ∀ s t, b s = true → b t = true → b (Nat.land s t) = true)
    {t : ℕ} (ht : t < 64) (hbt : b t = true) {k} {C : Prop} {L : List ℕ} {M p q}
    (hS : St vp vn p0 q0 b L M p q) (hn : bt M t = false)
    (h : ins vp vn t k (t :: L) L M p q = true)
    (hk : ∀ L' M p q, L ⊆ L' → t ∈ L' → k L' M p q = true → St vp vn p0 q0 b L' M p q → C) : C := by
  have e : Nat.land t t = t := Nat.and_self t
  rw [ins, e, hn] at h
  refine ins_sound hcl hbt (L0 := t :: L) (fun L' M' p' q' h0 h1 h2 => hk L' M' p' q'
    (fun x hx => h0 (List.mem_cons_of_mem _ hx)) (h0 List.mem_cons_self) h1 h2) L _ _ _ _ hS.mem
    (List.Subset.refl _) h (hS.cons ht hbt (by rw [hn]; exact Bool.false_ne_true))

def valf (vp vn : ℕ → ℕ) (b : ℕ → Bool) : ℤ :=
  ∑ s ∈ range 64, if b s = true then ((vp s : ℤ) - vn s) else 0

theorem prune {vp vn p0 q0 b L M p q} (hS : St vp vn p0 q0 b L M p q) (r : List ℕ) (rn : ℕ)
    (hr : (r.map fun t => vn t - vp t).sum ≤ rn)
    (H : ∀ s < 64, b s = true → s ∈ L ∨ s ∈ r ∨ vn s ≤ vp s) (h : q + rn ≤ p) :
    0 ≤ (p0 : ℤ) - q0 + valf vp vn b := by
  have h1 : (p : ℤ) - q = p0 - q0 + ∑ s ∈ L.toFinset, ((vp s : ℤ) - vn s) := by
    rw [List.sum_toFinset _ hS.nd, hS.hp, hS.hq]
    have : ∀ l : List ℕ, (l.map fun s => ((vp s : ℤ) - vn s)).sum = ((l.map vp).sum : ℕ) - ((l.map vn).sum : ℕ) := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; push_cast; ring
    rw [this]; push_cast; ring
  have h2 : ∑ s ∈ r.toFinset, ((vn s - vp s : ℕ) : ℤ) ≤ rn := by
    have h3 : ∀ l : List ℕ, ∑ s ∈ l.toFinset, (vn s - vp s) ≤ (l.map fun t => vn t - vp t).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.toFinset_cons, List.map_cons, List.sum_cons]
        by_cases ha : a ∈ l.toFinset
        · rw [insert_eq_of_mem ha]; omega
        · rw [sum_insert ha]; omega
    have := (h3 r).trans hr
    exact_mod_cast this
  have h3 : ∑ s ∈ L.toFinset, ((vp s : ℤ) - vn s) - ∑ s ∈ r.toFinset, ((vn s - vp s : ℕ) : ℤ)
      ≤ valf vp vn b := by
    have hL : L.toFinset ⊆ range 64 := fun s hs => mem_range.mpr (hS.mem s (List.mem_toFinset.mp hs)).1
    have e1 : ∑ s ∈ L.toFinset, ((vp s : ℤ) - vn s) =
        ∑ s ∈ range 64, if s ∈ L then ((vp s : ℤ) - vn s) else 0 := by
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext s
      simp only [List.mem_toFinset, mem_filter, mem_range]
      exact ⟨fun h => ⟨(hS.mem s h).1, h⟩, fun h => h.2⟩
    have e2 : ∑ s ∈ range 64, (if s ∈ r then ((vn s - vp s : ℕ) : ℤ) else 0) ≤
        ∑ s ∈ r.toFinset, ((vn s - vp s : ℕ) : ℤ) := by
      rw [← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg (fun s hs => List.mem_toFinset.mpr (mem_filter.mp hs).2)
        fun _ _ _ => Int.natCast_nonneg _
    rw [e1]
    refine le_trans (sub_le_sub_left e2 _) ?_
    rw [← sum_sub_distrib, valf]
    refine sum_le_sum fun s hs => ?_
    have hs' := mem_range.mp hs
    by_cases hb : b s = true
    · rw [if_pos hb]
      rcases H s hs' hb with h | h | h
      · rw [if_pos h]; split_ifs <;> omega
      · rw [if_pos h]; split_ifs <;> omega
      · split_ifs <;> omega
    · rw [if_neg hb, if_neg fun h => hb (hS.mem s h).2]
      split_ifs <;> omega
  have h4 : (q : ℤ) + rn ≤ p := by exact_mod_cast h
  linarith

theorem srch_sound {vp vn p0 q0 b} (hcl : ∀ s t, b s = true → b t = true → b (Nat.land s t) = true)
    {leaf : ℕ → Bool} {K : ℕ → Prop} (hK : ∀ s, K s → vn s ≤ vp s) :
    ∀ (r L : List ℕ) (M p q rn : ℕ), (∀ t ∈ r, t < 64) → (r.map fun t => vn t - vp t).sum ≤ rn →
      (∀ s < 64, b s = true → s ∈ L ∨ s ∈ r ∨ K s) →
      srch vp vn leaf r L M p q rn = true → St vp vn p0 q0 b L M p q →
      0 ≤ (p0 : ℤ) - q0 + valf vp vn b ∨
        ∃ (L : List ℕ) (M : ℕ), leaf M = true ∧ (∀ a ∈ L, a < 64 ∧ b a = true) ∧ (∀ s, bt M s = true ↔ s ∈ L) ∧
          ∀ s < 64, b s = true → s ∈ L ∨ K s := by
  intro r
  induction r with
  | nil =>
    intro L M p q rn _ _ H h hS
    rw [srch] at h
    cases hc : Nat.ble q p with
    | true =>
      left
      refine prune hS [] 0 (by simp) (fun s hs hb => ?_) (by simpa using Nat.le_of_ble_eq_true hc)
      rcases H s hs hb with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (hK s h))
    | false =>
      rw [hc] at h
      refine Or.inr ⟨L, M, h, hS.mem, hS.bit, fun s hs hb => ?_⟩
      rcases H s hs hb with h | h | h
      · exact Or.inl h
      · exact absurd h List.not_mem_nil
      · exact Or.inr h
  | cons t r ih =>
    intro L M p q rn hr hrn H h hS
    rw [srch] at h
    have hr' : ∀ t ∈ r, t < 64 := fun x hx => hr x (List.mem_cons_of_mem _ hx)
    have hrn' : (r.map fun t => vn t - vp t).sum ≤ Nat.sub rn (Nat.sub (vn t) (vp t)) := by
      rw [List.map_cons, List.sum_cons] at hrn
      change _ ≤ rn - (vn t - vp t)
      omega
    cases hc : Nat.ble (Nat.add q rn) p with
    | true =>
      left
      refine prune hS (t :: r) rn hrn (fun s hs hb => ?_) (Nat.le_of_ble_eq_true hc)
      rcases H s hs hb with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (hK s h))
    | false =>
      rw [hc] at h
      cases hm : bt M t with
      | true =>
        rw [hm] at h
        refine ih L M p q _ hr' hrn' (fun s hs hb => ?_) h hS
        rcases H s hs hb with h | h | h
        · exact Or.inl h
        · rcases List.mem_cons.mp h with rfl | h
          · exact Or.inl ((hS.bit _).mp hm)
          · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      | false =>
        rw [hm] at h
        change cond (srch vp vn leaf r L M p q (Nat.sub rn (Nat.sub (vn t) (vp t)))) _ false = true at h
        cases h1 : srch vp vn leaf r L M p q (Nat.sub rn (Nat.sub (vn t) (vp t))) with
        | false => rw [h1] at h; exact absurd h Bool.false_ne_true
        | true =>
          rw [h1] at h
          by_cases hb : b t = true
          · refine ins_mem hcl (hr t List.mem_cons_self) hb hS hm h fun L' M' p' q' h2 h3 h4 h5 =>
              ih L' M' p' q' _ hr' hrn' (fun s hs hb => ?_) h4 h5
            rcases H s hs hb with h | h | h
            · exact Or.inl (h2 h)
            · rcases List.mem_cons.mp h with rfl | h
              · exact Or.inl h3
              · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
          · refine ih L M p q _ hr' hrn' (fun s hs hb' => ?_) h1 hS
            rcases H s hs hb' with h | h | h
            · exact Or.inl h
            · rcases List.mem_cons.mp h with rfl | h
              · exact absurd hb' hb
              · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)

theorem initL_sound {vp vn p0 q0 b} {ok : ℕ → Bool} {k} {C : Prop} :
    ∀ as L M p q, (∀ a ∈ as, a < 64 ∧ a ∉ L) → as.Nodup → (∀ a ∈ as, ok a = true → b a = true) →
      initL vp vn ok k as L M p q = true → St vp vn p0 q0 b L M p q →
      (∀ L' M p q, L ⊆ L' → (∀ a ∈ as, ok a = true → a ∈ L') → k L' M p q = true →
        St vp vn p0 q0 b L' M p q → C) → C := by
  intro as
  induction as with
  | nil => intro L M p q _ _ _ h hS hk; exact hk L M p q (List.Subset.refl _) (by simp) h hS
  | cons a as ih =>
    intro L M p q ha hnd hok h hS hk
    rw [initL] at h
    obtain ⟨n1, n2⟩ := List.nodup_cons.mp hnd
    have hok' : ∀ a ∈ as, ok a = true → b a = true := fun x hx => hok x (List.mem_cons_of_mem _ hx)
    cases hc : ok a with
    | true =>
      rw [hc] at h
      obtain ⟨h1, h2⟩ := ha a List.mem_cons_self
      refine ih _ _ _ _ (fun x hx => ⟨(ha x (List.mem_cons_of_mem _ hx)).1, fun h' => ?_⟩) n2 hok' h
        (hS.cons h1 (hok a List.mem_cons_self hc) fun h' => h2 ((hS.bit a).mp h')) ?_
      · rcases List.mem_cons.mp h' with rfl | h'
        · exact n1 hx
        · exact (ha x (List.mem_cons_of_mem _ hx)).2 h'
      · intro L' M' p' q' h3 h4 h5 h6
        refine hk L' M' p' q' (fun x hx => h3 (List.mem_cons_of_mem _ hx)) (fun x hx hx' => ?_) h5 h6
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h3 List.mem_cons_self
        · exact h4 x hx hx'
    | false =>
      rw [hc] at h
      refine ih _ _ _ _ (fun x hx => ha x (List.mem_cons_of_mem _ hx)) n2 hok' h hS ?_
      intro L' M' p' q' h3 h4 h5 h6
      refine hk L' M' p' q' h3 (fun x hx hx' => ?_) h5 h6
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [hc] at hx'; exact absurd hx' Bool.false_ne_true
      · exact h4 x hx hx'

theorem restL_sound {vp vn : ℕ → ℕ} {ok : ℕ → Bool} {k} {C : Prop} :
    ∀ as r rn, (∀ a ∈ as, a < 64) → (∀ a ∈ r, a < 64) → (r.map fun t => vn t - vp t).sum ≤ rn →
      restL vp vn ok k as r rn = true →
      (∀ r' rn, r ⊆ r' → (∀ a ∈ as, ok a = true → a ∈ r') → (∀ a ∈ r', a < 64) →
        (r'.map fun t => vn t - vp t).sum ≤ rn → k r' rn = true → C) → C := by
  intro as
  induction as with
  | nil => intro r rn _ h1 h2 h hk; exact hk r rn (List.Subset.refl _) (by simp) h1 h2 h
  | cons a as ih =>
    intro r rn ha h1 h2 h hk
    rw [restL] at h
    have ha' : ∀ a ∈ as, a < 64 := fun x hx => ha x (List.mem_cons_of_mem _ hx)
    cases hc : ok a with
    | true =>
      rw [hc] at h
      refine ih _ _ ha' (fun x hx => ?_) ?_ h ?_
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ha _ List.mem_cons_self
        · exact h1 x hx
      · rw [List.map_cons, List.sum_cons]
        change _ ≤ rn + (vn a - vp a)
        omega
      · intro r' rn' h3 h4 h5 h6 h7
        refine hk r' rn' (fun x hx => h3 (List.mem_cons_of_mem _ hx)) (fun x hx hx' => ?_) h5 h6 h7
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h3 List.mem_cons_self
        · exact h4 x hx hx'
    | false =>
      rw [hc] at h
      refine ih _ _ ha' h1 h2 h ?_
      intro r' rn' h3 h4 h5 h6 h7
      refine hk r' rn' h3 (fun x hx hx' => ?_) h5 h6 h7
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [hc] at hx'; exact absurd hx' Bool.false_ne_true
      · exact h4 x hx hx'

theorem ord_all : ∀ s < 64, s ∈ ord := by decide +kernel
theorem ord_lt : ∀ s ∈ ord, s < 64 := by decide +kernel
theorem ord_nd : ord.Nodup := by decide +kernel

theorem run_sound {vp vn : ℕ → ℕ} {leaf ok0 ok1 : ℕ → Bool} {p0 q0 : ℕ} {b : ℕ → Bool}
    {K : ℕ → Prop} (h : run vp vn leaf ok0 ok1 p0 q0 = true)
    (hcl : ∀ s t, b s = true → b t = true → b (Nat.land s t) = true)
    (hK : ∀ s, K s → vn s ≤ vp s) (h0 : ∀ s < 64, ok0 s = true → b s = true)
    (h1 : ∀ s < 64, b s = true → ok0 s = true ∨ ok1 s = true ∨ K s) :
    0 ≤ (p0 : ℤ) - q0 + valf vp vn b ∨
      ∃ M, leaf M = true ∧ ∀ s < 64, (bt M s = true → b s = true) ∧ (b s = true → bt M s = true ∨ K s) := by
  rw [run] at h
  refine initL_sound (vp := vp) (vn := vn) (p0 := p0) (q0 := q0) (b := b) ord [] 0 p0 q0
    (fun a ha => ⟨ord_lt a ha, List.not_mem_nil⟩) ord_nd (fun a ha => h0 a (ord_lt a ha)) h
    ⟨by simp, fun s => by simp [bt_iff], List.nodup_nil, by simp, by simp⟩ ?_
  intro L M p q _ h2 h3 h4
  refine restL_sound ord [] 0 ord_lt (by simp) (by simp) h3 ?_
  intro r rn _ h5 h6 h7 h8
  have H : ∀ s < 64, b s = true → s ∈ L ∨ s ∈ r ∨ K s := by
    intro s hs hb
    rcases h1 s hs hb with h | h | h
    · exact Or.inl (h2 s (ord_all s hs) h)
    · exact Or.inr (Or.inl (h5 s (ord_all s hs) h))
    · exact Or.inr (Or.inr h)
  rcases srch_sound hcl hK r L M p q rn h6 h7 H h8 h4 with h | ⟨L', M', a1, a2, a3, a4⟩
  · exact Or.inl h
  · exact Or.inr ⟨M', a1, fun s hs => ⟨fun h => (a2 s ((a3 s).mp h)).2, fun h => (a4 s hs h).imp (a3 s).mpr id⟩⟩

/-- The search for the negative families, with the sets in `I` present and the sets in `O` absent. -/
def runA (I O : ℕ) : Bool :=
  run (fun _ => 6) (fun t => 2 * pc t) (fun M => tab.elem M)
    (fun t => cond (Nat.ble (pc t) 1) true (bt I t))
    (fun t => cond (Nat.ble 2 (pc t)) (cond (bt I t) false (cond (bt O t) false true)) false) 0 0
def ngs (M : ℕ) : ℕ := (List.range 6).foldr (fun k a => cond (ng M k) (tot M + a) a) 0
def ngi (M : ℕ) : ℕ := (List.range 6).foldr (fun k a => cond (ng M k) (2 * inn M k + a) a) 0
def kt2 (M : ℕ) : Bool := bt M 63 && Nat.blt (6 * tot M) (2 * sin M) && Nat.ble (2 * sin M) (6 * tot M + 6) &&
  (List.range 6).all (fun j => bt M (2 ^ j)) && Nat.ble (4 * sin M + ngs M) (12 * tot M + ngi M)

set_option maxHeartbeats 40000000 in
set_option maxHeartbeats 20000000 in
theorem kA1 : runA 0 (2 ^ 61 + 2 ^ 62) = true := by decide +kernel

set_option maxHeartbeats 20000000 in
theorem kA2 : runA (2 ^ 61) (2 ^ 62) = true := by decide +kernel

set_option maxHeartbeats 20000000 in
theorem kA3 : runA (2 ^ 62) (2 ^ 61) = true := by decide +kernel

set_option maxHeartbeats 20000000 in
theorem kA4 : runA (2 ^ 60 + 2 ^ 61 + 2 ^ 62) 0 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
theorem kLow : (List.range 63).all (fun l => run (fun _ => pc l) (fun t => 2 * pc t) (fun _ => false)
    (fun t => cond (Nat.ble (pc t) 1) (Nat.beq (Nat.land t l) t) false)
    (fun t => cond (Nat.ble 2 (pc t)) (Nat.beq (Nat.land t l) t) false) 0 0) = true := by decide +kernel

theorem k2 : tab.all kt2 = true := by decide +kernel

theorem kc : ∀ M ∈ tab, ∃ j < 6, ∀ s < 64, bt M s = true → bt s j = false → pc s ≤ 2 := by decide +kernel

/-- Signed count of `j`. -/
def EE (b : ℕ → Bool) (j : ℕ) : ℤ :=
  ∑ s ∈ range 64, if b s = true then (if bt s j = true then -1 else 1) else 0

theorem pc_card : ∀ s < 64, pc s = ((range 6).filter fun j => bt s j = true).card := by decide +kernel
theorem pc_and : ∀ z < 64, ∀ s < 64, (∑ j ∈ range 6, if bt z j = true then (if bt s j = true then (-1 : ℤ) else 1) else 0)
    = (pc z : ℤ) - 2 * (pc (Nat.land s z) : ℤ) := by decide +kernel
theorem land_eq : ∀ s < 64, ∀ l < 64, (∀ j < 6, bt s j = true → bt l j = true) → Nat.land s l = s := by
  decide +kernel
theorem pc_mono : ∀ s < 64, pc s ≤ 6 := by decide +kernel
theorem pc_one : ∀ t < 64, pc t = 1 → ∃ j < 6, t = 2 ^ j := by decide +kernel
theorem pc_zero : ∀ t < 64, pc t = 0 → t = 0 := by decide +kernel
theorem bt_pow : ∀ j < 6, ∀ i < 6, bt (2 ^ j) i = true → i = j := by decide +kernel
theorem bt_pow' : ∀ j < 6, bt (2 ^ j) j = true := by decide +kernel
theorem all6 {p : ℕ → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3) (h4 : p 4) (h5 : p 5) :
    ∀ j < 6, p j := by
  intro j hj
  interval_cases j <;> assumption

def zz (g : ℕ → Bool) (i : ℕ) : ℕ :=
  (List.range i).foldr (fun k a => cond (g k) (Nat.add (Nat.shiftLeft 1 k) a) a) 0

theorem zz_spec (g : ℕ → Bool) : ∀ i ≤ 6, zz g i < 2 ^ i ∧ ∀ j, bt (zz g i) j = true ↔ j < i ∧ g j = true := by
  have key : ∀ i, zz g i < 2 ^ i ∧ ∀ j, bt (zz g i) j = true ↔ j < i ∧ g j = true := by
    intro i
    induction i with
    | zero => exact ⟨by simp [zz], fun j => by simp [zz, bt_iff]⟩
    | succ i ih =>
      have aux : ∀ (l : List ℕ) (c : ℕ), l.foldr (fun k a => cond (g k) (Nat.add (Nat.shiftLeft 1 k) a) a) c =
          l.foldr (fun k a => cond (g k) (Nat.add (Nat.shiftLeft 1 k) a) a) 0 + c := by
        intro l c
        induction l with
        | nil => simp
        | cons x l ih =>
          rw [List.foldr_cons, List.foldr_cons, ih]
          cases g x
          · rfl
          · exact (Nat.add_assoc _ _ _).symm
      have e : zz g (i + 1) = zz g i + cond (g i) (2 ^ i) 0 := by
        rw [zz, List.range_succ, List.foldr_append, aux, List.foldr_cons, List.foldr_nil]
        have h : cond (g i) (Nat.add (Nat.shiftLeft 1 i) 0) 0 = cond (g i) (2 ^ i) 0 := by
          have h' : Nat.add (Nat.shiftLeft 1 i) 0 = 2 ^ i := Nat.one_shiftLeft i
          rw [h']
        rw [h, zz]
      obtain ⟨h1, h2⟩ := ih
      rw [e]
      cases hg : g i with
      | false =>
        refine ⟨by rw [pow_succ]; simp only [cond_false]; omega, fun j => ?_⟩
        rw [cond_false, Nat.add_zero, h2]
        constructor
        · rintro ⟨a, b⟩; exact ⟨by omega, b⟩
        · rintro ⟨a, b⟩
          refine ⟨?_, b⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp a with h | rfl
          · exact h
          · rw [hg] at b; exact absurd b Bool.false_ne_true
      | true =>
        refine ⟨by rw [pow_succ]; simp only [cond_true]; omega, fun j => ?_⟩
        rw [cond_true, bt_iff, Nat.add_comm]
        rcases lt_trichotomy j i with h | rfl | h
        · rw [Nat.testBit_two_pow_add_gt h, ← bt_iff, h2]
          exact ⟨fun h' => ⟨by omega, h'.2⟩, fun h' => ⟨h, h'.2⟩⟩
        · rw [Nat.testBit_two_pow_add_eq, ← bt_iff]
          refine ⟨fun _ => ⟨by omega, hg⟩, fun _ => ?_⟩
          cases hb : bt (zz g j) j with
          | false => rfl
          | true => exact absurd ((h2 j).mp hb).1 (lt_irrefl _)
        · rw [Nat.testBit_lt_two_pow]
          · exact ⟨fun h' => absurd h' Bool.false_ne_true, fun h' => absurd h'.1 (by omega)⟩
          · calc 2 ^ i + zz g i < 2 ^ i + 2 ^ i := by omega
              _ = 2 ^ (i + 1) := by rw [pow_succ]; ring
              _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) h
  exact fun i _ => key i

/-- A family of subsets of six labelled points, closed under intersection; `rho` are the points which
represent an atom. -/
structure Cod (b : ℕ → Bool) (rho : Finset ℕ) : Prop where
  cl : ∀ s t, b s = true → b t = true → b (Nat.land s t) = true
  zero : b 0 = true
  sub : rho ⊆ range 6
  live : ∀ j ∈ rho, b (2 ^ j) = true ∨ ∀ s < 64, b s = true → ¬ bt s j = true
  dead : ∀ j < 6, j ∉ rho → ∀ s < 64, b s = true → ¬ bt s j = true

theorem Cod.mask {b rho} (h : Cod b rho) : ∃ l < 64, (∀ j < 6, bt l j = true ↔ b (2 ^ j) = true) ∧
    (∀ s < 64, b s = true → Nat.land s l = s) ∧ pc l ≤ rho.card := by
  obtain ⟨hl, hz⟩ := zz_spec (fun j => b (2 ^ j)) 6 le_rfl
  generalize zz (fun j => b (2 ^ j)) 6 = l at hl hz
  have hb : ∀ j < 6, bt l j = b (2 ^ j) := fun j hj => by
    rw [Bool.eq_iff_iff, hz]
    exact ⟨fun h => h.2, fun h => ⟨hj, h⟩⟩
  norm_num at hl
  have hr : ∀ j < 6, ∀ s < 64, b s = true → bt s j = true → j ∈ rho ∧ b (2 ^ j) = true := by
    intro j hj s hs hbs hsj
    by_cases hjr : j ∈ rho
    · refine ⟨hjr, ?_⟩
      rcases h.live j hjr with h' | h'
      · exact h'
      · exact absurd hsj (h' s hs hbs)
    · exact absurd hsj (h.dead j hj hjr s hs hbs)
  refine ⟨l, hl, fun j hj => by rw [hb j hj], fun s hs hbs => ?_, ?_⟩
  · exact land_eq s hs l hl fun j hj hsj => by rw [hb j hj]; exact (hr j hj s hs hbs hsj).2
  · rw [pc_card l hl]
    refine card_le_card fun j hj => ?_
    obtain ⟨h1, h2⟩ := mem_filter.mp hj
    have h1' := mem_range.mp h1
    rw [hb j h1'] at h2
    exact (hr j h1' (2 ^ j) (by interval_cases j <;> norm_num) h2 (bt_pow' j h1')).1

/-- Sum of the signed counts over the representatives. -/
theorem Cod.sum {b rho} (h : Cod b rho) :
    ∑ j ∈ rho, EE b j = ∑ s ∈ range 64, if b s = true then ((rho.card : ℤ) - 2 * pc s) else 0 := by
  simp only [EE]
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  have hs' := mem_range.mp hs
  split_ifs with hb
  · have h1 : ∑ j ∈ rho, (if bt s j = true then (-1 : ℤ) else 1) =
        ∑ j ∈ rho, (1 - 2 * (if bt s j = true then (1 : ℤ) else 0)) :=
      sum_congr rfl fun j _ => by split_ifs <;> norm_num
    rw [h1, sum_sub_distrib, ← mul_sum, ← sum_filter, sum_const, sum_const, pc_card s hs']
    have h2 : rho.filter (fun j => bt s j = true) = (range 6).filter fun j => bt s j = true := by
      ext j
      simp only [mem_filter]
      refine ⟨fun h' => ⟨h.sub h'.1, h'.2⟩, fun h' => ⟨?_, h'.2⟩⟩
      by_contra hj
      exact h.dead j (mem_range.mp h'.1) hj s hs' hb h'.2
    rw [h2]
    simp
  · simp

theorem ble_iff {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b := Iff.of_eq Nat.ble_eq
theorem beq_iff' {a b : ℕ} : Nat.beq a b = true ↔ a = b := Iff.of_eq Nat.beq_eq

theorem sing_of {b : ℕ → Bool} {l : ℕ} (h0 : b 0 = true) (hl : ∀ j < 6, bt l j = true ↔ b (2 ^ j) = true)
    (t : ℕ) (ht : t < 64) (h1 : pc t ≤ 1) (h2 : Nat.land t l = t) : b t = true := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h | h
  · rw [pc_zero t ht h]; exact h0
  · obtain ⟨j, hj, rfl⟩ := pc_one t ht h
    refine (hl j hj).mp ?_
    have h3 := bt_pow' j hj
    rw [← h2, bt_iff] at h3
    change ((2 ^ j &&& l).testBit j) = true at h3
    rw [Nat.testBit_and, Bool.and_eq_true] at h3
    rw [bt_iff]
    exact h3.2

theorem nope : ∀ s < 64, ¬ bt 0 s = true := by decide +kernel
theorem mem61 : ∀ s < 64, bt (2 ^ 61) s = true → s = 61 := by decide +kernel
theorem mem62 : ∀ s < 64, bt (2 ^ 62) s = true → s = 62 := by decide +kernel
theorem mem2 : ∀ s < 64, bt (2 ^ 61 + 2 ^ 62) s = true → s = 61 ∨ s = 62 := by decide +kernel
theorem mem3 : ∀ s < 64, bt (2 ^ 60 + 2 ^ 61 + 2 ^ 62) s = true → s = 60 ∨ s = 61 ∨ s = 62 := by decide +kernel

theorem runA_sound {b : ℕ → Bool} (hcl : ∀ s t, b s = true → b t = true → b (Nat.land s t) = true)
    (h1 : ∀ s < 64, pc s ≤ 1 → b s = true) (I O : ℕ) (hr : runA I O = true)
    (hI : ∀ s < 64, bt I s = true → b s = true) (hO : ∀ s < 64, bt O s = true → b s = false) :
    0 ≤ valf (fun _ => 6) (fun t => 2 * pc t) b ∨ ∃ M ∈ tab, ∀ s < 64, b s = bt M s := by
  rcases run_sound (b := b) (K := fun _ => False) hr hcl (fun _ h => h.elim)
    (fun s hs hs' => by
      cases hc : Nat.ble (pc s) 1 with
      | false => rw [hc] at hs'; exact hI s hs hs'
      | true => exact h1 s hs (ble_iff.mp hc))
    (fun s hs hb => by
      rcases Nat.lt_or_ge (pc s) 2 with h' | h'
      · left; rw [ble_iff.mpr (show pc s ≤ 1 by omega)]; rfl
      · cases ci : bt I s with
        | true => left; cases Nat.ble (pc s) 1 <;> rfl
        | false =>
          right; left
          have co : bt O s = false := by
            rw [← Bool.not_eq_true]; intro h; rw [hO s hs h] at hb; exact Bool.false_ne_true hb
          rw [ble_iff.mpr h', co]; rfl) with h5 | ⟨M, h5, h6⟩
  · left; simpa using h5
  · refine Or.inr ⟨M, List.elem_iff.mp h5, fun s hs => ?_⟩
    have := h6 s hs
    rw [Bool.eq_iff_iff]
    exact ⟨fun h' => (this.2 h').resolve_right id, this.1⟩

/-- The classification of the families with negative total. -/
theorem classify {b rho} (h : Cod b rho) (hneg : ∑ j ∈ rho, EE b j < 0) :
    ∃ M ∈ tab, ∀ s < 64, b s = bt M s := by
  obtain ⟨l, hl, h1, h2, h3⟩ := h.mask
  rw [h.sum] at hneg
  have h4 : ∑ s ∈ range 64, (if b s = true then ((pc l : ℤ) - 2 * pc s) else 0) < 0 := by
    refine lt_of_le_of_lt (sum_le_sum fun s _ => ?_) hneg
    have : (pc l : ℤ) ≤ rho.card := by exact_mod_cast h3
    split_ifs <;> linarith
  by_cases h63 : l = 63
  · subst h63
    have hl' : ∀ s < 64, Nat.land s 63 = s := by decide +kernel
    have R := runA_sound h.cl (fun s hs hs' => sing_of h.zero h1 s hs hs' (hl' s hs))
    have R' : 0 ≤ valf (fun _ => 6) (fun t => 2 * pc t) b ∨ ∃ M ∈ tab, ∀ s < 64, b s = bt M s := by
      cases c2 : b 62 with
      | false =>
        cases c1 : b 61 with
        | false =>
          refine R _ _ kA1 (fun s hs hm => absurd hm (nope s hs)) fun s hs hm => ?_
          rcases mem2 s hs hm with rfl | rfl
          · exact c1
          · exact c2
        | true =>
          exact R _ _ kA2 (fun s hs hm => (mem61 s hs hm).symm ▸ c1) fun s hs hm => (mem62 s hs hm).symm ▸ c2
      | true =>
        cases c1 : b 61 with
        | false =>
          exact R _ _ kA3 (fun s hs hm => (mem62 s hs hm).symm ▸ c2) fun s hs hm => (mem61 s hs hm).symm ▸ c1
        | true =>
          refine R _ _ kA4 (fun s hs hm => ?_) fun s hs hm => absurd hm (nope s hs)
          rcases mem3 s hs hm with rfl | rfl | rfl
          · exact h.cl 61 62 c1 c2
          · exact c1
          · exact c2
    rcases R' with h5 | h5
    · exfalso
      rw [valf] at h5
      have e : pc 63 = 6 := by decide +kernel
      rw [e] at h4
      push_cast at h5 h4
      linarith
    · exact h5
  · exfalso
    have hk := List.all_eq_true.mp kLow l (List.mem_range.mpr (by omega))
    rcases run_sound (b := b) (K := fun _ => False) hk h.cl (fun _ h => h.elim)
      (fun s hs hs' => by
        cases hc : Nat.ble (pc s) 1 with
        | false => rw [hc] at hs'; exact absurd hs' Bool.false_ne_true
        | true => rw [hc] at hs'; exact sing_of h.zero h1 s hs (ble_iff.mp hc) (beq_iff'.mp hs'))
      (fun s hs hb => by
        have h7 := beq_iff'.mpr (h2 s hs hb)
        rcases Nat.lt_or_ge (pc s) 2 with h' | h'
        · left
          rw [ble_iff.mpr (show pc s ≤ 1 by omega)]
          exact h7
        · right; left
          rw [ble_iff.mpr h']
          exact h7) with h5 | ⟨M, h5, _⟩
    · rw [valf] at h5
      push_cast at h5 h4
      linarith
    · exact absurd h5 Bool.false_ne_true

theorem fold_sum (c : ℕ → Bool) (F : ℕ → ℕ) (l : List ℕ) (hl : l.Nodup) :
    l.foldr (fun s a => cond (c s) (F s + a) a) 0 = ∑ s ∈ l.toFinset, if c s = true then F s else 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hl
    rw [List.foldr_cons, ih h2, List.toFinset_cons, sum_insert (by simpa using h1)]
    cases c a <;> simp

theorem ord_fin : ord.toFinset = range 64 := by decide +kernel

theorem tot_eq (M : ℕ) : tot M = ∑ s ∈ range 64, if bt M s = true then 1 else 0 := by
  rw [← ord_fin, ← fold_sum (bt M) (fun _ => 1) ord ord_nd, tot]
  congr 1
  funext s a
  cases bt M s
  · rfl
  · change a + 1 = 1 + a
    omega

theorem inn_eq (M j : ℕ) :
    inn M j = ∑ s ∈ range 64, if bt M s = true then (if bt s j = true then 1 else 0) else 0 := by
  rw [← ord_fin, ← fold_sum (bt M) (fun s => if bt s j = true then 1 else 0) ord ord_nd, inn]
  congr 1
  funext s a
  cases bt M s
  · rfl
  · change ((s >>> j) &&& 1) + a = _ + a
    congr 1
    have h : bt s j = Nat.beq ((s >>> j) &&& 1) 1 := rfl
    rw [h, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (s >>> j) with h | h <;> rw [h] <;> rfl

theorem EE_eq {b : ℕ → Bool} {M : ℕ} (h : ∀ s < 64, b s = bt M s) (j : ℕ) :
    EE b j = (tot M : ℤ) - 2 * inn M j := by
  rw [tot_eq, inn_eq, EE]
  push_cast
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun s hs => ?_
  rw [h s (mem_range.mp hs)]
  split_ifs <;> norm_num

theorem ng_iff {b : ℕ → Bool} {M : ℕ} (h : ∀ s < 64, b s = bt M s) (j : ℕ) :
    ng M j = true ↔ EE b j < 0 := by
  rw [EE_eq h, ng, Nat.blt, Nat.ble_eq]
  change tot M + 1 ≤ 2 * inn M j ↔ _
  omega

theorem six_sum (F : ℕ → ℤ) : ∑ j ∈ range 6, F j = F 0 + F 1 + F 2 + F 3 + F 4 + F 5 := by
  simp [sum_range_succ]

theorem EE_sum {b : ℕ → Bool} {M : ℕ} (h : ∀ s < 64, b s = bt M s) :
    ∑ j ∈ range 6, EE b j = 6 * (tot M : ℤ) - 2 * sin M := by
  rw [six_sum, EE_eq h, EE_eq h, EE_eq h, EE_eq h, EE_eq h, EE_eq h, sin]
  push_cast
  ring


theorem range_nd (n : ℕ) : (List.range n).Nodup := List.nodup_range
theorem range_fin (n : ℕ) : (List.range n).toFinset = range n := by
  ext; simp

/-- Facts of the table in terms of the signed counts. -/
theorem facts {b : ℕ → Bool} {M : ℕ} (hM : M ∈ tab) (h : ∀ s < 64, b s = bt M s) :
    b 63 = true ∧ (∀ j < 6, b (2 ^ j) = true) ∧ 2 * ((xx M : ℕ) : ℤ) - 12 = 2 * ∑ j ∈ range 6, EE b j ∧
    0 ≤ ∑ j ∈ range 6, (if EE b j < 0 then (1 : ℤ) else 2) * EE b j := by
  have h2 := List.all_eq_true.mp k2 M hM
  simp only [kt2, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h2
  obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := h2
  have a3' := ble_iff.mp a3
  have a5' := ble_iff.mp a5
  refine ⟨by rw [h 63 (by norm_num)]; exact a1, fun j hj => ?_, ?_, ?_⟩
  · rw [h _ (by interval_cases j <;> norm_num)]; exact a4 j hj
  · rw [EE_sum h, xx]
    push_cast [Nat.cast_sub a3']
    ring
  · have e1 : ngs M = ∑ j ∈ range 6, if ng M j = true then tot M else 0 := by
      rw [← range_fin, ← fold_sum (ng M) (fun _ => tot M) _ (range_nd 6), ngs]
    have e2 : ngi M = ∑ j ∈ range 6, if ng M j = true then 2 * inn M j else 0 := by
      rw [← range_fin, ← fold_sum (ng M) (fun k => 2 * inn M k) _ (range_nd 6), ngi]
    have e3 : ∑ j ∈ range 6, (if EE b j < 0 then (1 : ℤ) else 2) * EE b j =
        2 * ∑ j ∈ range 6, EE b j - ((ngs M : ℕ) : ℤ) + ((ngi M : ℕ) : ℤ) := by
      rw [e1, e2]
      push_cast
      rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      have h5 := ng_iff h j
      by_cases h6 : EE b j < 0
      · rw [if_pos h6, if_pos (h5.mpr h6), if_pos (h5.mpr h6), EE_eq h]; ring
      · rw [if_neg h6, if_neg fun h' => h6 (h5.mp h'), if_neg fun h' => h6 (h5.mp h')]; ring
    rw [e3, EE_sum h]
    have : (4 * (sin M : ℤ) + ngs M) ≤ 12 * tot M + ngi M := by exact_mod_cast a5'
    linarith


section Points


variable {α : Type*} [DecidableEq α]

/-- The hypotheses on the family and on the representatives of the atoms. -/
structure Fam (D : Finset (Finset α)) (R : Finset α) : Prop where
  zero : ∅ ∈ D
  cl : ∀ S ∈ D, ∀ T ∈ D, S ∩ T ∈ D
  atom : ∀ k, ∃ V ∈ D, k ∈ V ∧ ∀ T ∈ D, T ⊆ V → T.Nonempty → T = V
  rep : ∀ k, ∃ r ∈ R, ∀ T ∈ D, k ∈ T ↔ r ∈ T
  uni : ∀ r ∈ R, ∀ s ∈ R, (∀ T ∈ D, r ∈ T ↔ s ∈ T) → r = s

def ee (D : Finset (Finset α)) (Q : Finset α) (k : α) : ℤ :=
  ((D.filter fun T => T ⊆ Q ∧ k ∉ T).card : ℤ) - ((D.filter fun T => T ⊆ Q ∧ k ∈ T).card : ℤ)

def xs (D : Finset (Finset α)) (R Q : Finset α) : ℤ := ∑ k ∈ Q.filter (· ∈ R), ee D Q k

def emb (f : ℕ → α) (s : ℕ) : Finset α := ((range 6).filter fun j => bt s j = true).image f

def code (D : Finset (Finset α)) (R Q : Finset α) (f : ℕ → α) (s : ℕ) : Bool :=
  decide (∃ T ∈ D, T ⊆ Q ∧ T ∩ R = emb f s)

/-- `f` lists the six points of `Q`. -/
structure En (Q : Finset α) (f : ℕ → α) : Prop where
  inj : ∀ i < 6, ∀ j < 6, f i = f j → i = j
  img : (range 6).image f = Q

theorem En.mem {Q : Finset α} {f} (h : En Q f) {j : ℕ} (hj : j < 6) : f j ∈ Q := by
  rw [← h.img]; exact mem_image_of_mem f (mem_range.mpr hj)

theorem En.ex {Q : Finset α} {f} (h : En Q f) {k} (hk : k ∈ Q) : ∃ j < 6, f j = k := by
  rw [← h.img] at hk
  obtain ⟨j, hj, e⟩ := mem_image.mp hk
  exact ⟨j, mem_range.mp hj, e⟩

theorem En.mem_emb {Q : Finset α} {f} (h : En Q f) {j : ℕ} (hj : j < 6) (s : ℕ) :
    f j ∈ emb f s ↔ bt s j = true := by
  constructor
  · intro h'
    obtain ⟨i, hi, e⟩ := mem_image.mp h'
    obtain ⟨h1, h2⟩ := mem_filter.mp hi
    rwa [← h.inj i (mem_range.mp h1) j hj e]
  · exact fun h' => mem_image_of_mem f (mem_filter.mpr ⟨mem_range.mpr hj, h'⟩)

theorem En.emb_sub {Q : Finset α} {f} (h : En Q f) (s : ℕ) : emb f s ⊆ Q := by
  rw [← h.img]; exact image_subset_image (filter_subset _ _)

theorem bt_land (s t j : ℕ) : bt (Nat.land s t) j = true ↔ bt s j = true ∧ bt t j = true := by
  rw [bt_iff, bt_iff, bt_iff]
  change ((s &&& t).testBit j) = true ↔ _
  rw [Nat.testBit_and, Bool.and_eq_true]

theorem En.ext {Q : Finset α} {f} (h : En Q f) {A B : Finset α} (hA : A ⊆ Q) (hB : B ⊆ Q)
    (H : ∀ j < 6, f j ∈ A ↔ f j ∈ B) : A = B := by
  ext k
  constructor
  · intro hk
    obtain ⟨j, hj, rfl⟩ := h.ex (hA hk)
    exact (H j hj).mp hk
  · intro hk
    obtain ⟨j, hj, rfl⟩ := h.ex (hB hk)
    exact (H j hj).mpr hk

theorem En.emb_land {Q : Finset α} {f} (h : En Q f) (s t : ℕ) :
    emb f (Nat.land s t) = emb f s ∩ emb f t := by
  refine h.ext (h.emb_sub _) (inter_subset_left.trans (h.emb_sub _)) fun j hj => ?_
  rw [mem_inter, h.mem_emb hj, h.mem_emb hj, h.mem_emb hj, bt_land]

theorem En.emb_surj {Q : Finset α} {f} (h : En Q f) {S : Finset α} (hS : S ⊆ Q) :
    ∃ s < 64, emb f s = S := by
  obtain ⟨h1, h2⟩ := zz_spec (fun j => decide (f j ∈ S)) 6 le_rfl
  refine ⟨_, by simpa using h1, h.ext (h.emb_sub _) hS fun j hj => ?_⟩
  rw [h.mem_emb hj, h2]
  simp [hj]

theorem En.emb_inj {Q : Finset α} {f} (h : En Q f) {s t : ℕ} (hs : s < 64) (ht : t < 64)
    (e : emb f s = emb f t) : s = t := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  by_cases hj : j < 6
  · rw [Bool.eq_iff_iff, ← bt_iff, ← bt_iff, ← h.mem_emb hj, ← h.mem_emb hj, e]
  · have h64 : 64 ≤ 2 ^ j := (show 64 = 2 ^ 6 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

theorem code_iff {D : Finset (Finset α)} {R Q : Finset α} {f} {s : ℕ} :
    code D R Q f s = true ↔ ∃ T ∈ D, T ⊆ Q ∧ T ∩ R = emb f s := decide_eq_true_iff

theorem Fam.trace {D : Finset (Finset α)} {R} (F : Fam D R) {S T} (hS : S ∈ D) (hT : T ∈ D)
    (e : S ∩ R = T ∩ R) : S = T := by
  ext k
  obtain ⟨r, hr, h⟩ := F.rep k
  rw [h S hS, h T hT]
  have : r ∈ S ∩ R ↔ r ∈ T ∩ R := by rw [e]
  simpa [hr] using this

theorem Fam.sing {D : Finset (Finset α)} {R} (F : Fam D R) {k} (hk : {k} ∈ D) : k ∈ R := by
  obtain ⟨r, hr, h⟩ := F.rep k
  have := (h _ hk).mp (mem_singleton_self k)
  rwa [mem_singleton.mp this] at hr

theorem code_cod {D : Finset (Finset α)} {R Q : Finset α} {f} (F : Fam D R) (h : En Q f) :
    Cod (code D R Q f) ((range 6).filter fun j => f j ∈ R) := by
  refine ⟨?_, ?_, filter_subset _ _, ?_, ?_⟩
  · intro s t hs ht
    obtain ⟨S, h1, h2, h3⟩ := code_iff.mp hs
    obtain ⟨T, k1, k2, k3⟩ := code_iff.mp ht
    refine code_iff.mpr ⟨S ∩ T, F.cl S h1 T k1, inter_subset_left.trans h2, ?_⟩
    rw [h.emb_land, ← h3, ← k3]
    ext k; simp only [mem_inter]; tauto
  · refine code_iff.mpr ⟨∅, F.zero, empty_subset _, ?_⟩
    rw [empty_inter]
    refine h.ext (empty_subset _) (h.emb_sub _) fun j hj => ?_
    rw [h.mem_emb hj, bt_iff]; simp
  · intro j hj
    obtain ⟨h1, h2⟩ := mem_filter.mp hj
    have hj' := mem_range.mp h1
    obtain ⟨V, hV, hk, hVm⟩ := F.atom (f j)
    have hsub : ∀ T ∈ D, f j ∈ T → V ⊆ T := fun T hT hjT => by
      have := hVm (V ∩ T) (F.cl V hV T hT) inter_subset_left ⟨f j, mem_inter.mpr ⟨hk, hjT⟩⟩
      exact this ▸ inter_subset_right
    by_cases hVQ : V ⊆ Q
    · left
      refine code_iff.mpr ⟨V, hV, hVQ, h.ext (inter_subset_left.trans hVQ) (h.emb_sub _) fun i hi => ?_⟩
      rw [h.mem_emb hi]
      constructor
      · intro hiV
        obtain ⟨a, b⟩ := mem_inter.mp hiV
        have : f i = f j := F.uni _ b _ h2 fun T hT => by
          constructor
          · intro hiT
            have := hVm (V ∩ T) (F.cl V hV T hT) inter_subset_left ⟨f i, mem_inter.mpr ⟨a, hiT⟩⟩
            exact (mem_inter.mp (this.symm ▸ hk)).2
          · exact fun hjT => hsub T hT hjT a
        rw [h.inj i hi j hj' this]
        exact bt_pow' j hj'
      · intro hb
        rw [bt_pow j hj' i hi hb]
        exact mem_inter.mpr ⟨hk, h2⟩
    · right
      intro s _ hs hbs
      obtain ⟨T, k1, k2, k3⟩ := code_iff.mp hs
      have := (h.mem_emb hj' s).mpr hbs
      rw [← k3] at this
      exact hVQ ((hsub T k1 (mem_inter.mp this).1).trans k2)
  · intro j hj hjr s _ hs hbs
    obtain ⟨T, k1, k2, k3⟩ := code_iff.mp hs
    have := (h.mem_emb hj s).mpr hbs
    rw [← k3] at this
    exact hjr (mem_filter.mpr ⟨mem_range.mpr hj, (mem_inter.mp this).2⟩)

theorem ee_code {D : Finset (Finset α)} {R Q : Finset α} {f} (F : Fam D R) (h : En Q f) {j : ℕ}
    (hj : j < 6) (hjR : f j ∈ R) : ee D Q (f j) = EE (code D R Q f) j := by
  have h1 : ee D Q (f j) = ∑ T ∈ D.filter (· ⊆ Q), if f j ∈ T then (-1 : ℤ) else 1 := by
    rw [ee, ← filter_filter, ← filter_filter, sum_ite, sum_const, sum_const]
    simp only [nsmul_eq_mul]
    ring
  rw [h1, EE, ← sum_filter]
  symm
  have ex : ∀ s ∈ (range 64).filter (fun s => code D R Q f s = true), ∃ T ∈ D, T ⊆ Q ∧ T ∩ R = emb f s :=
    fun s hs => code_iff.mp (mem_filter.mp hs).2
  choose! t ht using ex
  refine sum_bij (fun s _ => t s) (fun s hs => ?_) (fun s hs s' hs' e => ?_) (fun T hT => ?_) (fun s hs => ?_)
  · exact mem_filter.mpr ⟨(ht s hs).1, (ht s hs).2.1⟩
  · refine h.emb_inj (mem_range.mp (mem_filter.mp hs).1) (mem_range.mp (mem_filter.mp hs').1) ?_
    rw [← (ht s hs).2.2, ← (ht s' hs').2.2]
    exact congrArg (· ∩ R) e
  · obtain ⟨h2, h3⟩ := mem_filter.mp hT
    obtain ⟨s, hs, e⟩ := h.emb_surj (inter_subset_left.trans h3 : T ∩ R ⊆ Q)
    have hm : s ∈ (range 64).filter (fun s => code D R Q f s = true) :=
      mem_filter.mpr ⟨mem_range.mpr hs, code_iff.mpr ⟨T, h2, h3, e.symm⟩⟩
    exact ⟨s, hm, F.trace (ht s hm).1 h2 ((ht s hm).2.2.trans e)⟩
  · refine if_congr ?_ rfl rfl
    rw [← h.mem_emb hj, ← (ht s hs).2.2, mem_inter]
    simp [hjR]

theorem En.sum {R Q : Finset α} {f} (h : En Q f) (G : α → ℤ) :
    ∑ k ∈ Q.filter (· ∈ R), G k = ∑ j ∈ (range 6).filter (fun j => f j ∈ R), G (f j) := by
  have e : Q.filter (· ∈ R) = ((range 6).filter (fun j => f j ∈ R)).image f := by
    rw [← h.img, filter_image]
  rw [e, sum_image]
  intro i hi j hj e
  exact h.inj i (mem_range.mp (mem_filter.mp hi).1) j (mem_range.mp (mem_filter.mp hj).1) e

theorem xs_code {D : Finset (Finset α)} {R Q : Finset α} {f} (F : Fam D R) (h : En Q f) :
    xs D R Q = ∑ j ∈ (range 6).filter (fun j => f j ∈ R), EE (code D R Q f) j := by
  rw [xs, h.sum]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨h1, h2⟩ := mem_filter.mp hj
  exact ee_code F h (mem_range.mp h1) h2

/-- A set with negative total contains only points that are members of `D`, and it is a member. -/
theorem full {D : Finset (Finset α)} {R Q : Finset α} {f} (F : Fam D R) (h : En Q f)
    (hx : xs D R Q < 0) : (∀ k ∈ Q, {k} ∈ D) ∧ Q ⊆ R ∧ Q ∈ D := by
  rw [xs_code F h] at hx
  obtain ⟨M, hM, hb⟩ := classify (code_cod F h) hx
  obtain ⟨F1, F2, _, _⟩ := facts hM hb
  have hR : Q ⊆ R := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := h.ex hk
    obtain ⟨T, _, _, k3⟩ := code_iff.mp (F2 j hj)
    have := (h.mem_emb hj _).mpr (bt_pow' j hj)
    rw [← k3] at this
    exact (mem_inter.mp this).2
  refine ⟨fun k hk => ?_, hR, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := h.ex hk
    obtain ⟨T, k1, k2, k3⟩ := code_iff.mp (F2 j hj)
    rw [inter_eq_left.mpr (k2.trans hR)] at k3
    have : T = {f j} := by
      rw [k3]
      refine h.ext (h.emb_sub _) (singleton_subset_iff.mpr (h.mem hj)) fun i hi => ?_
      rw [h.mem_emb hi, mem_singleton]
      exact ⟨fun hb => by rw [bt_pow j hj i hi hb], fun e => by rw [h.inj i hi j hj e]; exact bt_pow' j hj⟩
    exact this ▸ k1
  · obtain ⟨T, k1, k2, k3⟩ := code_iff.mp F1
    rw [inter_eq_left.mpr (k2.trans hR)] at k3
    have : T = Q := by
      rw [k3]
      refine h.ext (h.emb_sub _) (Finset.Subset.refl _) fun i hi => ?_
      rw [h.mem_emb hi]
      exact ⟨fun _ => h.mem hi, fun _ => (by decide +kernel : ∀ i < 6, bt 63 i = true) i hi⟩
    exact this ▸ k1

/-- On live points the code is membership. -/
theorem code_live {D : Finset (Finset α)} {R Q : Finset α} {f} (F : Fam D R) {s : ℕ}
    (hl : ∀ k ∈ emb f s, {k} ∈ D) (hQ : emb f s ⊆ Q) : code D R Q f s = true ↔ emb f s ∈ D := by
  have hR : emb f s ⊆ R := fun k hk => F.sing (hl k hk)
  constructor
  · intro hs
    obtain ⟨T, k1, k2, k3⟩ := code_iff.mp hs
    have : T = emb f s := by
      refine Finset.Subset.antisymm (fun t ht => ?_) (k3 ▸ inter_subset_left)
      obtain ⟨r, hr, h⟩ := F.rep t
      have h1 : r ∈ emb f s := k3 ▸ mem_inter.mpr ⟨(h T k1).mp ht, hr⟩
      have := (h _ (hl r h1)).mpr (mem_singleton_self r)
      rw [mem_singleton.mp this]; exact h1
    exact this ▸ k1
  · exact fun hs => code_iff.mpr ⟨_, hs, hQ, inter_eq_left.mpr hR⟩

theorem ee_nonneg {D : Finset (Finset α)} {Q : Finset α} {k} (hk : k ∉ Q) : 0 ≤ ee D Q k := by
  rw [ee, (filter_eq_empty_iff (s := D) (p := fun T => T ⊆ Q ∧ k ∈ T)).mpr fun T _ h => hk (h.1 h.2)]
  simp


def uu (D : Finset (Finset α)) (R Q : Finset α) (k : α) : ℤ := if xs D R Q < 0 ∧ ee D Q k < 0 then 1 else 2

def GG (D : Finset (Finset α)) (R : Finset α) (q : Finset α × Finset α) : ℤ :=
  ∑ k ∈ q.1.filter (· ∈ R), uu D R q.2 k * ee D q.1 k

theorem GG_two {D : Finset (Finset α)} {R : Finset α} {q : Finset α × Finset α} (h : ¬ xs D R q.2 < 0) :
    GG D R q = 2 * xs D R q.1 := by
  rw [GG, xs, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [uu, if_neg fun h' => h h'.1]

omit [DecidableEq α] in
theorem listing (S : Finset α) (x : α) : ∃ a : ℕ → α, (∀ i < S.card, ∀ j < S.card, a i = a j → i = j) ∧
    (∀ i < S.card, a i ∈ S) ∧ ∀ k ∈ S, ∃ i < S.card, a i = k := by
  refine ⟨fun i => if h : i < S.card then (S.equivFin.symm ⟨i, h⟩ : α) else x, ?_, ?_, ?_⟩
  · intro i hi j hj e
    simp only [hi, hj, dif_pos] at e
    have := S.equivFin.symm.injective (Subtype.ext e)
    exact congrArg Fin.val this
  · intro i hi
    simp only [hi, dif_pos]
    exact (S.equivFin.symm ⟨i, hi⟩).2
  · intro k hk
    refine ⟨S.equivFin ⟨k, hk⟩, (S.equivFin ⟨k, hk⟩).2, ?_⟩
    simp

theorem listing2 {I Q : Finset α} (hIQ : I ⊆ Q) (hQ : Q.card = 6) {a : ℕ → α}
    (h1 : ∀ i < I.card, ∀ j < I.card, a i = a j → i = j) (h2 : ∀ i < I.card, a i ∈ I)
    (h3 : ∀ k ∈ I, ∃ i < I.card, a i = k) :
    ∃ f : ℕ → α, En Q f ∧ (∀ j < I.card, f j = a j) ∧ ∀ j < 6, I.card ≤ j → f j ∈ Q \ I := by
  obtain ⟨c, c1, c2, c3⟩ := listing (Q \ I) (a 0)
  have hc : (Q \ I).card = 6 - I.card := by rw [card_sdiff_of_subset hIQ, hQ]
  have hle : I.card ≤ 6 := hQ ▸ card_le_card hIQ
  rw [hc] at c1 c2 c3
  have f2 : ∀ j < 6, I.card ≤ j → (if j < I.card then a j else c (j - I.card)) ∈ Q \ I := by
    intro j hj hj'
    rw [if_neg (by omega)]
    exact c2 _ (by omega)
  refine ⟨fun j => if j < I.card then a j else c (j - I.card), ⟨?_, ?_⟩, fun j hj => if_pos hj, f2⟩
  · intro i hi j hj e
    by_cases hi' : i < I.card <;> by_cases hj' : j < I.card
    · simp only [hi', hj', if_true] at e; exact h1 i hi' j hj' e
    · exfalso
      have := f2 j hj (by omega)
      rw [← e, if_pos hi'] at this
      exact (mem_sdiff.mp this).2 (h2 i hi')
    · exfalso
      have := f2 i hi (by omega)
      rw [e, if_pos hj'] at this
      exact (mem_sdiff.mp this).2 (h2 j hj')
    · simp only [hi', hj', if_false] at e
      have := c1 _ (by omega) _ (by omega) e
      omega
  · ext k
    constructor
    · intro hk
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
      by_cases hj' : j < I.card
      · simp only [hj', if_true]; exact hIQ (h2 j hj')
      · exact (mem_sdiff.mp (f2 j (mem_range.mp hj) (by omega))).1
    · intro hk
      by_cases hkI : k ∈ I
      · obtain ⟨j, hj, e⟩ := h3 k hkI
        exact mem_image.mpr ⟨j, mem_range.mpr (by omega), by simp only [hj, if_true]; exact e⟩
      · obtain ⟨j, hj, e⟩ := c3 k (mem_sdiff.mpr ⟨hk, hkI⟩)
        refine mem_image.mpr ⟨I.card + j, mem_range.mpr (by omega), ?_⟩
        rw [if_neg (by omega), Nat.add_sub_cancel_left]; exact e


/-- A negative set has a centre: the members inside it without the centre have at most two points. -/
theorem centre {D : Finset (Finset α)} {R N : Finset α} (F : Fam D R) (hN : N.card = 6) (hx : xs D R N < 0) :
    N ⊆ R ∧ N ∈ D ∧ (∀ k ∈ N, {k} ∈ D) ∧ -6 ≤ xs D R N ∧
      ∃ c ∈ N, ∀ T ∈ D, T ⊆ N → c ∉ T → T.card ≤ 2 := by
  obtain ⟨f, h, _, _⟩ := listing2 (empty_subset N) hN (a := fun _ => (card_pos.mp (by omega : 0 < N.card)).choose)
    (by simp) (by simp) (by simp)
  obtain ⟨hs, hR, hND⟩ := full F h hx
  have hx' := hx
  rw [xs_code F h] at hx'
  obtain ⟨M, hM, hb⟩ := classify (code_cod F h) hx'
  have hrho : (range 6).filter (fun j => f j ∈ R) = range 6 :=
    filter_true_of_mem fun j hj => hR (h.mem (mem_range.mp hj))
  refine ⟨hR, hND, hs, ?_, ?_⟩
  · have h3 := (facts hM hb).2.2.1
    rw [xs_code F h, hrho]
    have : (0 : ℤ) ≤ (xx M : ℕ) := Int.natCast_nonneg _
    linarith
  · obtain ⟨j, hj, hj'⟩ := kc M hM
    refine ⟨f j, h.mem hj, fun T hT hTN hc => ?_⟩
    obtain ⟨s, hs', e⟩ := h.emb_surj hTN
    have h1 : code D R N f s = true := by
      rw [code_live F (fun k hk => hs k (h.emb_sub s hk)) (h.emb_sub s), e]; exact hT
    rw [hb s hs'] at h1
    have h2 : bt s j = false := by
      rw [← Bool.not_eq_true, ← h.mem_emb hj, e]; exact hc
    have h3 := hj' s hs' h1 h2
    rw [pc_card s hs'] at h3
    rw [← e]
    exact card_image_le.trans h3
end Points
section Dead
variable {α : Type*} [DecidableEq α]
theorem xs_sum (D : Finset (Finset α)) (R Q : Finset α) :
    xs D R Q = ∑ T ∈ D.filter (· ⊆ Q), (((Q ∩ R).card : ℤ) - 2 * (T ∩ R).card) := by
  have h1 : ∀ k, ee D Q k = ∑ T ∈ D.filter (· ⊆ Q), if k ∈ T then (-1 : ℤ) else 1 := by
    intro k
    rw [ee, ← filter_filter, ← filter_filter, sum_ite, sum_const, sum_const]
    simp only [nsmul_eq_mul]
    ring
  simp only [xs, h1]
  rw [sum_comm]
  refine sum_congr rfl fun T hT => ?_
  have hTQ := (mem_filter.mp hT).2
  have h2 : ∑ k ∈ Q.filter (· ∈ R), (if k ∈ T then (-1 : ℤ) else 1) =
      ∑ k ∈ Q.filter (· ∈ R), (1 - 2 * (if k ∈ T then (1 : ℤ) else 0)) :=
    sum_congr rfl fun k _ => by split_ifs <;> norm_num
  have h3 : (Q.filter (· ∈ R)).filter (· ∈ T) = T ∩ R := by
    ext k
    simp only [mem_filter, mem_inter]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hTQ h.1, h.2⟩, h.1⟩⟩
  rw [h2, sum_sub_distrib, ← mul_sum, ← sum_filter, sum_const, sum_const, h3, filter_mem_eq_inter]
  simp

theorem uu_bd (D : Finset (Finset α)) (R Q : Finset α) (k : α) : 1 ≤ uu D R Q k ∧ uu D R Q k ≤ 2 := by
  rw [uu]; split_ifs <;> norm_num

theorem uu_out {D : Finset (Finset α)} {R Q : Finset α} {k : α} (h : k ∉ Q) : uu D R Q k = 2 := by
  rw [uu, if_neg fun h' => not_lt.mpr (ee_nonneg h) h'.2]


theorem card_emb {Q : Finset α} {f} (h : En Q f) {s : ℕ} (hs : s < 64) : (emb f s).card = pc s := by
  rw [emb, card_image_of_injOn, pc_card s hs]
  intro i hi j hj e
  exact h.inj i (mem_range.mp (mem_filter.mp hi).1) j (mem_range.mp (mem_filter.mp hj).1) e

/-- A member with exactly one point which is not a member does not exist. -/
theorem nodead {D : Finset (Finset α)} {R : Finset α} (F : Fam D R) {T k} (hT : T ∈ D) (hk : k ∈ T)
    (hd : {k} ∉ D) (hl : ∀ x ∈ T, x ≠ k → {x} ∈ D) : False := by
  obtain ⟨V, hV, hkV, hm⟩ := F.atom k
  have e := hm (V ∩ T) (F.cl V hV T hT) inter_subset_left ⟨k, mem_inter.mpr ⟨hkV, hk⟩⟩
  have hVT : V ⊆ T := e ▸ inter_subset_right
  by_cases h : ∃ x ∈ V, x ≠ k
  · obtain ⟨x, hx, hxk⟩ := h
    have := hm {x} (hl x (hVT hx) hxk) (singleton_subset_iff.mpr hx) (singleton_nonempty x)
    rw [← this, mem_singleton] at hkV
    exact hxk hkV.symm
  · push Not at h
    exact hd ((eq_singleton_iff_unique_mem.mpr ⟨hkV, h⟩) ▸ hV)

theorem deadpos {D : Finset (Finset α)} {R Q : Finset α} (F : Fam D R) (hQ : Q.card = 6) {k} (hk : k ∈ Q)
    (hd : {k} ∉ D) : 0 ≤ xs D R Q := by
  by_contra h
  exact hd ((centre F hQ (not_le.mp h)).2.2.1 k hk)

def vv (z : ℤ) : ℤ := max (min z 12) (z - 12)

/-- Pair the elements of a finite set by an involution. -/
theorem pair_sum {β : Type*} [DecidableEq β] (Z : Finset β) (P : β → Prop) [DecidablePred P] (τ : β → β) (f : β → ℤ)
    (h1 : ∀ q ∈ Z, τ q ∈ Z) (h2 : ∀ q ∈ Z, τ (τ q) = q) (h3 : ∀ q ∈ Z, P (τ q) ↔ ¬ P q) :
    ∑ q ∈ Z, f q = ∑ q ∈ Z.filter P, (f q + f (τ q)) := by
  rw [sum_add_distrib, ← sum_filter_add_sum_filter_not Z P]
  congr 1
  symm
  refine sum_nbij' τ τ ?_ ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨a, b⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨h1 q a, fun h => (h3 q a).mp h b⟩
  · intro q hq
    obtain ⟨a, b⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨h1 q a, (h3 q a).mpr b⟩
  · intro q hq; exact h2 q (mem_filter.mp hq).1
  · intro q hq; exact h2 q (mem_filter.mp hq).1
  · intro q _; rfl

/-- Exchange of `k` and `a` in a set. -/
def fl (k a : α) (S : Finset α) : Finset α := S.map (Equiv.swap k a).toEmbedding

theorem mem_fl {k a : α} {S : Finset α} {x : α} : x ∈ fl k a S ↔ Equiv.swap k a x ∈ S := by
  rw [fl, mem_map_equiv, Equiv.symm_swap]
theorem fl_card (k a : α) (S : Finset α) : (fl k a S).card = S.card := card_map _
theorem fl_fl (k a : α) (S : Finset α) : fl k a (fl k a S) = S := by
  ext x; rw [mem_fl, mem_fl, Equiv.swap_apply_self]
theorem fl_eq {k a : α} {S : Finset α} (ha : a ∈ S) (hk : k ∉ S) : fl k a S = insert k (S.erase a) := by
  have hka : k ≠ a := fun e => hk (e ▸ ha)
  ext x
  rw [mem_fl, mem_insert, mem_erase]
  by_cases h1 : x = k
  · subst h1; simp [ha]
  · by_cases h2 : x = a
    · subst h2; simp [hk, h1]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; simp [h1, h2]
theorem mem_fl_ne {k a : α} {S : Finset α} {x : α} (h1 : x ≠ k) (h2 : x ≠ a) : x ∈ fl k a S ↔ x ∈ S := by
  rw [mem_fl, Equiv.swap_apply_of_ne_of_ne h1 h2]
theorem mem_fl_left {k a : α} {S : Finset α} : k ∈ fl k a S ↔ a ∈ S := by rw [mem_fl, Equiv.swap_apply_left]
theorem mem_fl_right {k a : α} {S : Finset α} : a ∈ fl k a S ↔ k ∈ S := by rw [mem_fl, Equiv.swap_apply_right]

/-- The halves of the cube of a matching. -/
def Hf (I U : Finset α) (ι : α → α) (q : Finset α × Finset α) : Prop :=
  q.1.card = 6 ∧ q.2.card = 6 ∧ q.1 ∩ q.2 = I ∧ q.1 ∪ q.2 = U ∧ ∀ x ∈ U \ I, (x ∈ q.1 ↔ ι x ∉ q.1)

def tf (k a : α) (q : Finset α × Finset α) : Finset α × Finset α := (fl k a q.1, fl k a q.2)

theorem Hf.not2 {I U : Finset α} {ι : α → α} {q : Finset α × Finset α} (h : Hf I U ι q) {x : α}
    (hx : x ∈ U \ I) : x ∈ q.2 ↔ x ∉ q.1 := by
  obtain ⟨_, _, h3, h4, _⟩ := h
  obtain ⟨a, b⟩ := mem_sdiff.mp hx
  rw [← h3, mem_inter] at b
  rw [← h4, mem_union] at a
  tauto

theorem Hf.flip {I U : Finset α} {ι : α → α} {q : Finset α × Finset α} (h : Hf I U ι q)
    (hι : ∀ x ∈ U \ I, ι x ∈ U \ I ∧ ι (ι x) = x) {k : α} (hk : k ∈ U \ I) : Hf I U ι (tf k (ι k) q) := by
  have hq := h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨ha, hkk⟩ := hι k hk
  have sw : ∀ x ∈ U \ I, Equiv.swap k (ι k) x ∈ U \ I ∧ ι (Equiv.swap k (ι k) x) = Equiv.swap k (ι k) (ι x) := by
    intro x hx
    by_cases e1 : x = k
    · subst e1; rw [Equiv.swap_apply_left, Equiv.swap_apply_right]; exact ⟨ha, hkk⟩
    · by_cases e2 : x = ι k
      · subst e2; rw [Equiv.swap_apply_right, hkk, Equiv.swap_apply_left]; exact ⟨hk, rfl⟩
      · have e3 : ι x ≠ k := fun e => e2 (by rw [← e, (hι x hx).2])
        have e4 : ι x ≠ ι k := fun e => e1 (by rw [← (hι x hx).2, e, hkk])
        rw [Equiv.swap_apply_of_ne_of_ne e1 e2, Equiv.swap_apply_of_ne_of_ne e3 e4]; exact ⟨hx, rfl⟩
  have fixI : ∀ x, x ∉ U \ I → Equiv.swap k (ι k) x = x := fun x hx =>
    Equiv.swap_apply_of_ne_of_ne (fun e => hx (e ▸ hk)) fun e => hx (e ▸ ha)
  have hIU : I ⊆ U := by rw [← h3, ← h4]; exact inter_subset_left.trans subset_union_left
  have mI : ∀ x, Equiv.swap k (ι k) x ∈ I ↔ x ∈ I := by
    intro x
    by_cases hx : x ∈ U \ I
    · exact ⟨fun h => absurd h (mem_sdiff.mp (sw x hx).1).2, fun h => absurd h (mem_sdiff.mp hx).2⟩
    · rw [fixI x hx]
  have mU : ∀ x, Equiv.swap k (ι k) x ∈ U ↔ x ∈ U := by
    intro x
    by_cases hx : x ∈ U \ I
    · exact ⟨fun _ => (mem_sdiff.mp hx).1, fun _ => (mem_sdiff.mp (sw x hx).1).1⟩
    · rw [fixI x hx]
  refine ⟨(fl_card _ _ _).trans h1, (fl_card _ _ _).trans h2, ?_, ?_, fun x hx => ?_⟩
  · ext x
    rw [← mI x, ← h3, tf, mem_inter, mem_fl, mem_fl, mem_inter]
  · ext x
    rw [← mU x, ← h4, tf, mem_union, mem_fl, mem_fl, mem_union]
  · rw [tf, mem_fl, mem_fl, ← (sw x hx).2]
    exact h5 _ (sw x hx).1

theorem tf_tf (k a : α) (q : Finset α × Finset α) : tf k a (tf k a q) = q := by
  rw [tf, tf, fl_fl, fl_fl]

theorem vv_nonneg {z : ℤ} (h : 0 ≤ z) : 0 ≤ vv z := by rw [vv]; omega
theorem vv_low {z : ℤ} (h : -12 ≤ z) : -12 ≤ vv z := by rw [vv]; omega
theorem vv_two {z : ℤ} (h : 1 ≤ z) : 2 ≤ vv (2 * z) := by rw [vv]; omega
theorem vv_four {z : ℤ} (h : 2 ≤ z) : 4 ≤ vv (2 * z) := by rw [vv]; omega

theorem Hf.swap {I U : Finset α} {ι : α → α} {q : Finset α × Finset α}
    (h : Hf I U ι q) (hι : ∀ x ∈ U \ I, ι x ∈ U \ I ∧ ι (ι x) = x) : Hf I U ι (q.2, q.1) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h2, h1, by rw [inter_comm, h3], by rw [union_comm, h4], fun x hx => ?_⟩
  have hn1 := Hf.not2 ⟨h1, h2, h3, h4, h5⟩ hx
  have hn2 := Hf.not2 ⟨h1, h2, h3, h4, h5⟩ (hι x hx).1
  rw [hn1, hn2]
  exact not_iff_not.mpr (h5 x hx)


end Dead
end OMA.AllActive

-- Local bounds and matching argument for the five active pairs.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/418562 (encoding and search adapted)
-- Credit: @Aranduil
namespace OMA.AllActive
open Finset

def total (b : ℕ → Bool) : ℤ :=
  ∑ t ∈ range 64, if b t then (6 - 2 * (pc t : ℤ)) else 0

def discount (b : ℕ → Bool) : ℕ :=
  if total b < 0 ∧ EE b 0 < 0 then 1 else 0

def external (b : ℕ → Bool) : Prop :=
  b 63 = true ∧ ∃ j < 6, 1 ≤ j ∧ ∀ t < 64, b t = true → bt t j = false → pc t ≤ 2

def free (b : ℕ → Bool) : Bool :=
  b 63 && (List.range 6).any (fun j => decide (1 ≤ j) && (List.range 64).all
    (fun t => decide (b t = true → bt t j = false → pc t ≤ 2)))

lemma free_spec (b) : free b = true ↔ external b := by
  simp only [free, external, Bool.and_eq_true, List.any_eq_true, List.mem_range,
    List.all_eq_true, decide_eq_true_eq]

lemma mono_vv {a b : ℤ} (h : a ≤ b) : vv a ≤ vv b := by unfold vv; omega
lemma discount_le (b) : discount b < 2 := by unfold discount; split <;> decide
def foldVal (b : ℕ → Bool) (f : ℕ → ℤ) : ℤ :=
  ord.foldr (fun s a => cond (b s) (f s + a) a) 0

lemma foldVal_eq (b : ℕ → Bool) (f : ℕ → ℤ) :
    foldVal b f = ∑ t ∈ range 64, if b t then f t else 0 := by
  have E (l : List ℕ) (hl : l.Nodup) :
      l.foldr (fun s a => cond (b s) (f s + a) a) 0 =
      ∑ t ∈ l.toFinset, if b t then f t else 0 := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      obtain ⟨h1, h2⟩ := List.nodup_cons.mp hl
      rw [List.foldr_cons, ih h2, List.toFinset_cons, sum_insert (by simpa using h1)]
      cases b a <;> simp
  rw [foldVal, E ord ord_nd, ord_fin]

def fTotal (b : ℕ → Bool) := foldVal b fun s => 6 - 2 * (pc s : ℤ)
def fEE (b : ℕ → Bool) (j : ℕ) := foldVal b fun s => if bt s j then -1 else 1

@[simp] lemma fTotal_eq (b) : fTotal b = total b := foldVal_eq _ _
@[simp] lemma fEE_eq (b j) : fEE b j = EE b j := foldVal_eq _ _

lemma search_value (f : ℕ → ℤ) (b : ℕ → Bool) :
    valf (fun t => (f t).toNat) (fun t => (-f t).toNat) b =
      ∑ t ∈ range 64, if b t then f t else 0 := by
  unfold valf
  refine sum_congr rfl fun s _ => ?_
  dsimp only
  split_ifs <;> omega


structure Ready (b : ℕ → Bool) : Prop where
  cod : Cod b (range 6)
  sing : ∀ t < 64, pc t ≤ 1 → b t = true

lemma sum_total {b} (h : Cod b (range 6)) : ∑ j ∈ range 6, EE b j = total b := by
  rw [h.sum, card_range, total]
  norm_num

def leafB (t : ℕ) := (!bt t 0) && Nat.beq (pc t) 2
def edges (b : ℕ → Bool) : ℤ :=
  ∑ t ∈ range 64, if b t then (if leafB t then 1 else 0) else 0
def fEdges (b : ℕ → Bool) := foldVal b fun s => if leafB s then 1 else 0
@[simp] lemma fEdges_eq (b) : fEdges b = edges b := foldVal_eq _ _

def cPair (t : ℕ) := bt t 0 && Nat.beq (pc t) 2
def hub (b : ℕ → Bool) := ∀ t < 64, cPair t = true → b t = true
def star (b : ℕ → Bool) :=
  b 63 = true ∧ hub b ∧ (∀ t < 64, b t = true → bt t 0 = false → pc t ≤ 2) ∧
  ∀ j < 6, 1 ≤ j → ∃ t < 64, b t = true ∧ bt t j = false ∧ 4 ≤ pc t
def high (b : ℕ → Bool) := ∃ t < 64, b t = true ∧ 4 ≤ pc t
def light (b : ℕ → Bool) := ∀ t < 64, b t = true → pc t ≤ 3
def apart (b : ℕ → Bool) := ∀ t < 64, b t = true → bt t 0 = false ∨ bt t 1 = false
def thin (b : ℕ → Bool) := ∀ t < 64, b t = true → bt t 0 = false → pc t ≤ 3

def wideB (b : ℕ → Bool) (j : ℕ) : Prop :=
  b (63 - 2 ^ j) = false ∧
  (∀ t < 64, bt t j = false → bt t 0 = true → pc t ≤ 4 → b t = true) ∧
  ∀ t < 64, bt t j = false → bt t 0 = false → b t = true → pc t ≤ 2
def rich (b : ℕ → Bool) : Prop :=
  b 63 = true ∧ ∃ j < 6, 1 ≤ j ∧ wideB b j

def fRich (b : ℕ → Bool) := b 63 && (List.range 6).any fun j =>
  decide (1 ≤ j) && !b (63 - 2 ^ j) &&
    (List.range 64).all (fun t => decide (bt t j = false → bt t 0 = true → pc t ≤ 4 → b t = true)) &&
    (List.range 64).all (fun t => decide (bt t j = false → bt t 0 = false → b t = true → pc t ≤ 2))

lemma rich_eq (b) : fRich b = true ↔ rich b := by
  simp only [fRich,rich,wideB,Bool.and_eq_true,Bool.not_eq_true',List.any_eq_true,
    List.mem_range,List.all_eq_true,decide_eq_true_eq,and_assoc]

structure MaskInfo (b u : ℕ → Bool) : Prop where
  p : edges b = edges u
  e : EE b 0 = EE u 0
  l : total b = total u
  c : free b = free u
  s : fRich b = fRich u
  a : star u → star b

lemma mask_info {b u : ℕ → Bool} (E : ∀ s < 64, b s = u s) : MaskInfo b u := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold edges
    refine sum_congr rfl fun s hs => ?_
    rw [E s (mem_range.mp hs)]
  · unfold EE
    refine sum_congr rfl fun s hs => ?_
    rw [E s (mem_range.mp hs)]
  · unfold total
    refine sum_congr rfl fun s hs => ?_
    rw [E s (mem_range.mp hs)]
  · rw [Bool.eq_iff_iff,free_spec,free_spec]
    unfold external
    rw [E 63 (by decide)]
    exact and_congr_right fun _ => exists_congr fun j => and_congr_right fun _ =>
      and_congr_right fun _ => forall_congr' fun s => forall_congr' fun hs => by rw [E s hs]
  · rw [Bool.eq_iff_iff,rich_eq,rich_eq]
    unfold rich
    rw [E 63 (by decide)]
    refine and_congr_right fun _ => exists_congr fun j => and_congr_right fun _ =>
      and_congr_right fun _ => ?_
    unfold wideB
    rw [E (63 - 2^j) (Nat.lt_succ_of_le (Nat.sub_le _ _))]
    refine and_congr_right fun _ => and_congr ?_ ?_ <;>
      exact forall_congr' fun s => forall_congr' fun hs => by rw [E s hs]
  · rintro ⟨F,A,C,K⟩
    refine ⟨(E 63 (by decide)).trans F, fun t ht he => (E t ht).trans (A t ht he),
      fun t ht h => C t ht ((E t ht).symm.trans h), fun j hj h => ?_⟩
    obtain ⟨t,ht,he,m⟩ := K j hj h
    exact ⟨t,ht,(E t ht).trans he,m⟩

def due (e : ℤ) := if e = 0 ∨ e = 3 ∨ e = 10 then (0 : ℤ) else if e = 1 then 3 else 8
def lev (e : ℤ) := if e = 10 then (0 : ℤ) else 24
def price (e f : ℤ) := min (due e + due f) (min (8 * e - 24 + lev f) (8 * f - 24 + lev e))
lemma due_b (e) : 0 ≤ due e ∧ due e ≤ 8 := by unfold due; split_ifs <;> decide
lemma lev_b (e) : 0 ≤ lev e ∧ lev e ≤ 24 := by unfold lev; split_ifs <;> decide

end OMA.AllActive

namespace OMA.AllActive
open Finset

def facet (j : ℕ) := 63 - 2 ^ j
def cover (b : ℕ → Bool) := zz (fun i => !b (facet i)) 6

lemma cover_lt (b) : cover b < 64 := (zz_spec (fun i => !b (facet i)) 6 le_rfl).1

lemma facet_rule : ∀ t < 64, pc t = 5 → t < 63 ∧ ∃ j < 6, t = facet j := by decide +kernel
lemma meet_facet : ∀ k < 64, ∀ j < 6, Nat.land k (facet j) = k ↔ bt k j = false := by
  decide +kernel

lemma cover_facet {b} {t} (ht : t < 64) (hp : pc t = 5) : Nat.land (cover b) t = cover b ↔
    b t = true := by
  obtain ⟨_,j,hj,rfl⟩ := facet_rule t ht hp
  rw [meet_facet _ (cover_lt _) j hj, ← Bool.not_eq_true,cover,(zz_spec (fun i => !b (facet i)) 6 le_rfl).2]
  simp [hj]

set_option maxHeartbeats 10000000 in
lemma meet_two : ∀ t < 63, pc t ≠ 5 → ∃ u < 63, ∃ v < 63,
    t < u ∧ t < v ∧ Nat.land u v = t := by decide +kernel

lemma cover_part {b} (H : Ready b) (t : ℕ) (ht : t < 63)
    (he : Nat.land (cover b) t = cover b) : b t = true := by
  by_cases hp : pc t = 5
  · exact (cover_facet (by omega : t < 64) hp).mp he
  obtain ⟨u,hu,v,hv,htu,htv,rfl⟩ := meet_two t ht hp
  have E : cover b &&& (u &&& v) = cover b := he
  have eu : cover b &&& u = cover b := by
    conv => lhs; lhs; rw [← E]
    rw [Nat.and_assoc, Nat.and_comm u v,Nat.and_assoc,Nat.and_self,Nat.and_comm v u,E]
  have ev : cover b &&& v = cover b := by
    conv => lhs; lhs; rw [← E]
    rw [Nat.and_assoc,Nat.and_assoc,Nat.and_self,E]
  exact H.cod.cl u v (cover_part H u hu eu) (cover_part H v hv ev)
termination_by 63 - t
decreasing_by all_goals omega



def halo (b : ℕ → Bool) : Prop :=
  b 63 = true ∧ ∃ j < 6, 1 ≤ j ∧ ∀ t < 64, b t = true → bt t j = false →
    pc t ≤ 2 ∨ (pc t = 3 ∧ bt t 0 = true)
def fHalo (b : ℕ → Bool) : Bool :=
  b 63 && (List.range 6).any fun j => decide (1 ≤ j) && (List.range 64).all
    (fun t => decide (b t = true → bt t j = false → pc t ≤ 2 ∨ (pc t = 3 ∧ bt t 0 = true)))
lemma halo_eq (b) : fHalo b = true ↔ halo b := by
  simp only [fHalo,halo,Bool.and_eq_true,List.any_eq_true,List.mem_range,List.all_eq_true,
    decide_eq_true_eq]
lemma halo_iff {b u : ℕ → Bool} (E : ∀ s < 64, b s = u s) : fHalo b = fHalo u := by
  rw [Bool.eq_iff_iff,halo_eq,halo_eq]
  unfold halo
  rw [E 63 (by decide)]
  exact and_congr_right fun _ => exists_congr fun j => and_congr_right fun _ =>
    and_congr_right fun _ => forall_congr' fun s => forall_congr' fun hs => by rw [E s hs]

def cost (z t : ℕ) : ℤ := 2 * (6 - 2 * (pc t : ℤ)) - (z : ℤ) * (if bt t 0 then -1 else 1)
def raw (b : ℕ → Bool) (z : ℕ) := 2 * total b - (z : ℤ) * EE b 0

def first1 (k t : ℕ) := Nat.ble (pc t) 1 || cPair t ||
  (Nat.blt t 63 && Nat.beq (Nat.land k t) k)
def rest1 (k t : ℕ) := !first1 k t && !(Nat.beq (pc t) 5)

def testH (M : ℕ) : Bool :=
  let b := bt M
  decide (fTotal b < 0 ∨ due (fEdges b) ≤ 2 * vv (2 * fTotal b) + (if fRich b then 3 else 0))
def testG (M : ℕ) : Bool :=
  let b := bt M
  decide (lev (fEdges b) ≤ 2 * (vv (2 * fTotal b - fEE b 0) + (if fHalo b then 8 else 0)))


def positive0 (t : ℕ) := Nat.land (Nat.shiftRight 25108406947392819180597037633803444599984182639427657943180 (Nat.mul 4 t)) 15
def negative0 (t : ℕ) := Nat.land (Nat.shiftRight 90696706299086040878675020580855995501120006150871131142463361997721682575360 (Nat.mul 4 t)) 15
theorem packed_cost0 : ∀ t < 64, (positive0 t : ℤ) - negative0 t = cost 0 t := by decide +kernel

def positive1 (t : ℕ) := Nat.land (Nat.shiftRight 119264933000115891021063925195727053662060422902289312208795 (Nat.mul 4 t)) 15
def negative1 (t : ℕ) := Nat.land (Nat.shiftRight 83885406932185088300856782809538602173747482850110001143395038495411976273920 (Nat.mul 4 t)) 15
theorem packed_cost1 : ∀ t < 64, (positive1 t : ℤ) - negative1 t = cost 1 t := by decide +kernel

def assess (k : ℕ) := run positive0 negative0 testH (first1 k) (rest1 k) 0 4 &&
  run positive1 negative1 testG (first1 k) (rest1 k) 0 12

end OMA.AllActive

namespace OMA.AllActive
set_option maxHeartbeats 15000000 in
theorem part0 : assess 0 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part1 : assess 1 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part2 : assess 2 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part3 : assess 3 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part4 : assess 4 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part5 : assess 5 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part6 : assess 6 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part7 : assess 7 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part8 : assess 8 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part9 : assess 9 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part10 : assess 10 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part11 : assess 11 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part12 : assess 12 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part13 : assess 13 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part14 : assess 14 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part15 : assess 15 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part16 : assess 16 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part17 : assess 17 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part18 : assess 18 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part19 : assess 19 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part20 : assess 20 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part21 : assess 21 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part22 : assess 22 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part23 : assess 23 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part24 : assess 24 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part25 : assess 25 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part26 : assess 26 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part27 : assess 27 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part28 : assess 28 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part29 : assess 29 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part30 : assess 30 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part31 : assess 31 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part32 : assess 32 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part33 : assess 33 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part34 : assess 34 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part35 : assess 35 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part36 : assess 36 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part37 : assess 37 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part38 : assess 38 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part39 : assess 39 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part40 : assess 40 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part41 : assess 41 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part42 : assess 42 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part43 : assess 43 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part44 : assess 44 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part45 : assess 45 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part46 : assess 46 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part47 : assess 47 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part48 : assess 48 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part49 : assess 49 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part50 : assess 50 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part51 : assess 51 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part52 : assess 52 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part53 : assess 53 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part54 : assess 54 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part55 : assess 55 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part56 : assess 56 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part57 : assess 57 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part58 : assess 58 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part59 : assess 59 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part60 : assess 60 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part61 : assess 61 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part62 : assess 62 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem part63 : assess 63 = true := by decide +kernel

theorem checked : ∀ k < 64, assess k = true := by
  intro k hk
  interval_cases k
  · exact part0
  · exact part1
  · exact part2
  · exact part3
  · exact part4
  · exact part5
  · exact part6
  · exact part7
  · exact part8
  · exact part9
  · exact part10
  · exact part11
  · exact part12
  · exact part13
  · exact part14
  · exact part15
  · exact part16
  · exact part17
  · exact part18
  · exact part19
  · exact part20
  · exact part21
  · exact part22
  · exact part23
  · exact part24
  · exact part25
  · exact part26
  · exact part27
  · exact part28
  · exact part29
  · exact part30
  · exact part31
  · exact part32
  · exact part33
  · exact part34
  · exact part35
  · exact part36
  · exact part37
  · exact part38
  · exact part39
  · exact part40
  · exact part41
  · exact part42
  · exact part43
  · exact part44
  · exact part45
  · exact part46
  · exact part47
  · exact part48
  · exact part49
  · exact part50
  · exact part51
  · exact part52
  · exact part53
  · exact part54
  · exact part55
  · exact part56
  · exact part57
  · exact part58
  · exact part59
  · exact part60
  · exact part61
  · exact part62
  · exact part63

end OMA.AllActive

namespace OMA.AllActive
open Finset

def init9 (t : ℕ) := Nat.ble (pc t) 1
def hub9 (t : ℕ) := init9 t || cPair t
def small9 (t : ℕ) := Nat.ble (pc t) 3
def short9 (t : ℕ) := (small9 t || (bt t 0 && Nat.ble (pc t) 4))
def sep9 (t : ℕ) := !(bt t 0) || !(bt t 1)
def sparse9 (t : ℕ) := bt t 0 || small9 t
def enough9 (t : ℕ) := init9 t || (cPair t && !bt t 1)
def donor9 (t : ℕ) := sparse9 t && !(Nat.beq t 63) && !(Nat.beq t 61)
def slice9 (y : Bool) (t : ℕ) : ℤ :=
  if bt t 0 = y then 5 - 2 * (pc t : ℤ) + (if y then 2 else 0) else 0
def net9 (t : ℕ) : ℤ := cost 0 t - 4 * (if leafB t then 1 else 0)
def bound9 (A B : ℕ → Bool) (f : ℕ → ℤ) (p q : ℕ) :=
  run (fun t => (f t).toNat) (fun t => (-f t).toNat) (fun _ => false)
    A (fun t => B t && !A t) p q

set_option maxHeartbeats 15000000 in
theorem checkTiny : ∀ z < 2, bound9 init9 small9 (cost z) 0 45 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem checkShort : ∀ z < 2, bound9 hub9 short9 (cost z) 0 40 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem checkSep : ∀ z < 2, bound9 init9 sep9 (cost z) 0 12 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem checkBoost : ∀ z < 2, bound9 enough9 (fun t => sep9 t && sparse9 t) (cost z) 0 50 = true := by
  decide +kernel
set_option maxHeartbeats 15000000 in
theorem checkNet : bound9 hub9 donor9 net9 0 8 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem checkDonor : bound9 hub9 donor9 (cost 1) 0 32 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem checkLow : bound9 init9 (fun t => !bt t 0) (slice9 false) 0 0 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem checkHigh : bound9 init9 (fun t => bt t 0) (slice9 true) 11 0 = true := by decide +kernel

lemma estimate {A B f p q b} (H : Ready b) (h : bound9 A B f p q = true)
    (hA : ∀ t < 64, A t = true → b t = true)
    (hB : ∀ t < 64, b t = true → B t = true ∨ f t = 0) :
    0 ≤ (p : ℤ) - q + ∑ t ∈ range 64, if b t then f t else 0 := by
  have K (s) (hs : f s = 0) : (-f s).toNat ≤ (f s).toNat := by simp [hs]
  have C (s) (hs : s < 64) (h : b s = true) :
      A s = true ∨ (B s && !A s) = true ∨ f s = 0 := by
    rcases hB s hs h with H|H
    · cases A s <;> simp [H]
    · exact Or.inr (Or.inr H)
  rcases run_sound h H.cod.cl K hA C with r|⟨_,e,_⟩
  · rw [search_value] at r
    exact r
  · contradiction

lemma raw_sum (b z) :
    (∑ t ∈ range 64, if b t then cost z t else 0) = raw b z := by
  rw [raw,total,EE,mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  unfold cost
  split_ifs <;> ring

lemma Ready.init {b} (H : Ready b) (t) (ht : t < 64) (h : init9 t = true) : b t = true :=
  H.sing t ht (ble_iff.mp h)
lemma Ready.hub9 {b} (H : Ready b) (K : hub b) (t) (ht : t < 64) (h : hub9 t = true) :
    b t = true := (Bool.or_eq_true _ _ |>.mp h).elim (H.init t ht) (K t ht)

lemma Ready.base {b} (H : Ready b) (hx : 0 ≤ total b) : -11 ≤ raw b 1 := by
  have L := estimate H checkLow H.init fun t _ _ => by
    cases e : bt t 0 <;> simp [slice9,e]
  have U := estimate H checkHigh H.init fun t _ _ => by
    cases e : bt t 0 <;> simp [slice9,e]
  have T : (∑ t ∈ range 64, if b t then slice9 false t else 0) +
      (∑ t ∈ range 64, if b t then slice9 true t else 0) = total b - EE b 0 := by
    rw [total,EE,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    cases e : bt t 0 <;> cases b t <;> simp [slice9,e] <;> ring
  unfold raw
  omega

lemma Ready.tiny {b} (H : Ready b) (k : light b) (z) (hz : z < 2) : 45 ≤ raw b z := by
  have h := estimate H (checkTiny z hz) H.init fun t ht he => Or.inl (ble_iff.mpr (k t ht he))
  rw [raw_sum] at h
  omega

lemma Ready.short {b} (H : Ready b) (U : hub b)
    (k : ∀ t < 64, b t = true → pc t ≤ 3 ∨ (bt t 0 = true ∧ pc t ≤ 4))
    (z) (hz : z < 2) : 40 ≤ raw b z := by
  have h := estimate H (checkShort z hz) (H.hub9 U) fun t ht he => Or.inl (by
    simp only [short9,small9,Bool.and_eq_true,Bool.or_eq_true,ble_iff]
    exact k t ht he)
  rw [raw_sum] at h
  omega

lemma Ready.sep {b} (H : Ready b) (k : apart b) (z) (hz : z < 2) : 12 ≤ raw b z := by
  have h := estimate H (checkSep z hz) H.init fun t ht he => Or.inl (by
    simpa [sep9] using k t ht he)
  rw [raw_sum] at h
  omega

lemma sparsity {b} (J : thin b) (t) (ht : t < 64) (he : b t = true) : sparse9 t = true := by
  simp only [sparse9,small9,Bool.or_eq_true,ble_iff]
  cases e : bt t 0
  · exact Or.inr (J t ht he e)
  exact Or.inl rfl

lemma Ready.boost {b} (H : Ready b) (k : apart b) (J : thin b)
    (U : ∀ t < 64, cPair t = true → bt t 1 = false → b t = true)
    (z) (hz : z < 2) : 50 ≤ raw b z := by
  have A (t) (ht : t < 64) (h : enough9 t = true) : b t = true := by
    simp only [enough9,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at h
    exact h.elim (H.init t ht) fun h => U t ht h.1 h.2
  have h := estimate H (checkBoost z hz) A fun t ht he => Or.inl (by
    exact (Bool.and_eq_true _ _).mpr ⟨by simpa [sep9] using k t ht he,sparsity J t ht he⟩)
  rw [raw_sum] at h
  omega

lemma Ready.donor {b} (H : Ready b) (U : hub b) (J : thin b) (F : b 63 = false)
    (G : b 61 = false) : 8 + 4 * edges b ≤ raw b 0 ∧ 32 ≤ raw b 1 := by
  have B (t) (ht : t < 64) (he : b t = true) : donor9 t = true := by
    have e : t ≠ 63 := by rintro rfl; simp [F] at he
    have d : t ≠ 61 := by rintro rfl; simp [G] at he
    simp only [donor9,Bool.and_eq_true]
    exact ⟨⟨sparsity J t ht he,by rw [Bool.not_eq_true', ← Bool.not_eq_true,beq_iff'];exact e⟩,by rw [Bool.not_eq_true', ← Bool.not_eq_true,beq_iff'];exact d⟩
  have L := estimate H checkNet (H.hub9 U) fun t ht he => Or.inl (B t ht he)
  have T := estimate H checkDonor (H.hub9 U) fun t ht he => Or.inl (B t ht he)
  have E : (∑ t ∈ range 64, if b t then net9 t else 0) = raw b 0 - 4 * edges b := by
    rw [← raw_sum,edges,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    unfold net9
    split_ifs <;> ring
  rw [E] at L
  rw [raw_sum] at T
  omega

end OMA.AllActive

namespace OMA.AllActive
open Finset

def fHub (b : ℕ → Bool) : Bool :=
  (List.range 64).all fun t => decide (cPair t = true → b t = true)
def fStar (b : ℕ → Bool) : Bool :=
  b 63 && (fHub b && ((List.range 64).all (fun t =>
    decide (b t = true → bt t 0 = false → pc t ≤ 2)) &&
    (List.range 6).all fun j => !decide (1 ≤ j) || (List.range 64).any
      (fun t => decide (b t = true ∧ bt t j = false ∧ 4 ≤ pc t))))
lemma hub_eq (b) : fHub b = true ↔ hub b := by
  simp only [fHub,hub,List.all_eq_true,List.mem_range,decide_eq_true_eq]
lemma star_eq (b) : fStar b = true ↔ star b := by
  simp only [fStar,star,hub_eq,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    List.mem_range,decide_eq_true_eq,Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
    imp_iff_not_or]

def starTest (M : ℕ) :=
  let b := bt M
  let x := fTotal b
  let e := fEE b 0
  let u := fEdges b
  decide (-6 ≤ x ∧ ((free b = true ∧
    (if e < 0 then 12 else 0) ≤ vv (2*x) + 16 ∧
    (if e < 0 then 12 else 0) ≤ vv (2*x-e) + 16) ∨
    (fStar b = true ∧ e < 0 ∧ 12 ≤ vv (2*x-e))) ∧
    (fHub b = true → e < 0 ∧ u ≤ 2 ∧ -24 + 8*u ≤ 2*vv (2*x) ∧ 12 ≤ vv (2*x-e)))

set_option maxHeartbeats 60000000 in
theorem testStars : tab.all starTest = true := by decide +kernel

lemma Ready.stars {b} (H : Ready b) (hx : total b < 0) :
    -6 ≤ total b ∧ ((external b ∧
    (if EE b 0 < 0 then 12 else 0) ≤ vv (raw b 0) + 16 ∧
    (if EE b 0 < 0 then 12 else 0) ≤ vv (raw b 1) + 16) ∨
    (star b ∧ EE b 0 < 0 ∧ 12 ≤ vv (raw b 1))) ∧
    (hub b → EE b 0 < 0 ∧ edges b ≤ 2 ∧ -24 + 8*edges b ≤ 2*vv (raw b 0) ∧
      12 ≤ vv (raw b 1)) := by
  obtain ⟨M,hM,em⟩ := classify H.cod (by rwa [sum_total H.cod])
  have K := List.all_eq_true.mp testStars M hM
  have E := mask_info em
  have hu : hub b → hub (bt M) := fun h t ht he => (em t ht).symm.trans (h t ht he)
  simp only [starTest,decide_eq_true_eq,fTotal_eq,fEE_eq,fEdges_eq,← E.l,← E.e,← E.p,← E.c,
    free_spec,star_eq,hub_eq] at K
  simp only [raw,Nat.cast_one,Nat.cast_zero,zero_mul,one_mul,sub_zero]
  exact ⟨K.1,K.2.1.imp_right (fun k => ⟨E.a k.1,k.2⟩),fun h => K.2.2 (hu h)⟩

end OMA.AllActive

namespace OMA.AllActive
open Finset

lemma split_search {b} (H : Ready b) (hU : hub b) {vp vn T q}
    (h : run vp vn T (first1 (cover b)) (rest1 (cover b)) 0 q = true) :
    (q : ℤ) ≤ valf vp vn b ∨ ∃ M, T M = true ∧ ∀ t < 64, b t = bt M t := by
  have h0 (t : ℕ) (ht : t < 64) (h : first1 (cover b) t = true) : b t = true := by
    simp only [first1,Bool.or_eq_true,Bool.and_eq_true,beq_iff',ble_iff,Nat.blt_eq] at h
    rcases h with (h|h)|⟨a,e⟩
    · exact H.sing t ht h
    · exact hU t ht h
    · exact cover_part H t a e
  have h1 (t : ℕ) (ht : t < 64) (h : b t = true) :
      first1 (cover b) t = true ∨ rest1 (cover b) t = true ∨ False := by
    by_cases hp : pc t = 5
    · left
      have ht' := (facet_rule t ht hp).1
      have he := (cover_facet ht hp).mpr h
      simp only [first1,Bool.or_eq_true,Bool.and_eq_true,beq_iff',ble_iff,Nat.blt_eq]
      exact Or.inr ⟨ht',he⟩
    have e : Nat.beq (pc t) 5 = false := by rw [← Bool.not_eq_true,beq_iff']; exact hp
    unfold rest1
    rw [e]
    cases first1 (cover b) t <;> simp
  rcases run_sound (K := fun _ => False) h H.cod.cl (fun _ h => h.elim) h0 h1 with h|⟨M,hM,he⟩
  · left; omega
  · exact Or.inr ⟨M,hM,fun s hs =>
      Bool.eq_iff_iff.mpr ⟨fun a => ((he s hs).2 a).resolve_right id, (he s hs).1⟩⟩

lemma packed_raw {vp vn z} (b) (h : ∀ t < 64, (vp t : ℤ) - (vn t : ℕ) = cost z t) :
    valf vp vn b = raw b z := by
  rw [← raw_sum,valf]
  refine sum_congr rfl fun s hs => ?_
  rw [h s (mem_range.mp hs)]

lemma Ready.plain {b} (H : Ready b) (hU : hub b) (hx : 0 ≤ total b) :
    due (edges b) ≤ 2 * vv (raw b 0) + (if fRich b then 3 else 0) := by
  have E := (Bool.and_eq_true _ _).mp (checked (cover b) (cover_lt _))
  rcases split_search H hU E.1 with h|⟨M,hM,he⟩
  · rw [packed_raw b packed_cost0] at h
    have := due_b (edges b)
    unfold vv
    split <;> omega
  · have P := mask_info he
    simp only [testH,decide_eq_true_eq,fTotal_eq,fEdges_eq,← P.l,← P.p,← P.s] at hM
    simpa [raw] using hM.resolve_left (not_lt.mpr hx)

lemma Ready.opposite {b} (H : Ready b) (hU : hub b) :
    lev (edges b) ≤ 2 * (vv (raw b 1) + (if fHalo b then 8 else 0)) := by
  have E := (Bool.and_eq_true _ _).mp (checked (cover b) (cover_lt _))
  rcases split_search H hU E.2 with h|⟨M,hM,he⟩
  · rw [packed_raw b packed_cost1] at h
    have := lev_b (edges b)
    unfold vv
    split <;> omega
  · have P := mask_info he
    simp only [testG,decide_eq_true_eq,fTotal_eq,fEE_eq,fEdges_eq,← P.l,← P.e,← P.p,← halo_iff he] at hM
    simpa [raw] using hM

end OMA.AllActive

namespace OMA.AllActive
open Finset
variable {α : Type*} [DecidableEq α]

def core2 (c a : α) : Finset α := {c,a}

structure Frame (D : Finset (Finset α)) (R : Finset α) (c a : α) : Prop where
  fam : Fam D R
  ca : c ≠ a

structure Window (D : Finset (Finset α)) (R : Finset α) (c a : α) (Q : Finset α) (b : ℕ → Bool) : Prop where
  frame : Frame D R c a
  hs : ∀ i ∈ Q, {i} ∈ D
  enc : ∃ f, En Q f ∧ f 0 = c ∧ f 1 = a ∧ b = code D R Q f

variable {D : Finset (Finset α)} {R Q : Finset α} {c a : α} {b : ℕ → Bool}

lemma Frame.card (H : Frame D R c a) : (core2 c a).card = 2 := by
  simp [core2,H.ca]

lemma Frame.window (H : Frame D R c a) (hq : Q.card = 6) (incl : core2 c a ⊆ Q)
    (hs : ∀ i ∈ Q, {i} ∈ D) : ∃ b, Window D R c a Q b := by
  let l : ℕ → α := fun j => if j = 0 then c else a
  have E : ∀ i < (core2 c a).card, ∀ j < (core2 c a).card, l i = l j → i = j := by
    rw [H.card]
    intro i hi j hj
    interval_cases i <;> interval_cases j <;> simp [l,H.ca,H.ca.symm]
  have F : ∀ i < (core2 c a).card, l i ∈ core2 c a := by
    rw [H.card]
    intro i hi
    interval_cases i <;> simp [l,core2]
  have G : ∀ k ∈ core2 c a, ∃ i < (core2 c a).card, l i = k := by
    rw [H.card]
    simp only [core2,mem_insert,mem_singleton]
    rintro k (rfl|rfl)
    · exact ⟨0,by decide,rfl⟩
    · exact ⟨1,by decide,rfl⟩
  obtain ⟨f,h,hf,-⟩ := listing2 incl hq E F G
  rw [H.card] at hf
  exact ⟨_,H,hs,f,h,hf 0 (by decide),hf 1 (by decide),rfl⟩

lemma Window.sub (W : Window D R c a Q b) : Q ⊆ R :=
  fun x hx => W.frame.fam.sing (W.hs x hx)

lemma Window.full (W : Window D R c a Q b) {f} (h : En Q f) :
    (range 6).filter (fun j => f j ∈ R) = range 6 :=
  filter_true_of_mem fun _j hj => W.sub (h.mem (mem_range.mp hj))

lemma Window.cod (W : Window D R c a Q b) : Cod b (range 6) := by
  obtain ⟨f,h,-,-,rfl⟩ := W.enc
  simpa only [W.full h] using code_cod W.frame.fam h

lemma Window.live (W : Window D R c a Q b) {f} (h : En Q f) (s : ℕ) :
    code D R Q f s = true ↔ emb f s ∈ D :=
  code_live W.frame.fam (fun k hk => W.hs k (h.emb_sub s hk)) (h.emb_sub s)

lemma Window.val (W : Window D R c a Q b) : xs D R Q = total b := by
  obtain ⟨f,h,-,-,rfl⟩ := W.enc
  rw [xs_code W.frame.fam h, W.full h, sum_total W.cod]

lemma Window.form (W : Window D R c a Q b) : b 3 = true ↔ core2 c a ∈ D := by
  obtain ⟨f,h,h0,h1,rfl⟩ := W.enc
  rw [W.live h,emb,show (range 6).filter (fun i => bt 3 i = true) = {0,1} by decide]
  simp [core2,h0,h1]

lemma Window.ready (W : Window D R c a Q b) : Ready b := by
  refine ⟨W.cod, ?_⟩
  obtain ⟨f,h,-,-,rfl⟩ := W.enc
  intro t ht hp
  rw [W.live h]
  have bound : (emb f t).card ≤ 1 := (card_emb h ht).le.trans hp
  by_cases he : emb f t = ∅
  · rw [he]; exact W.frame.fam.zero
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr he
  have hcard : (emb f t).card = 1 := le_antisymm bound (card_pos.mpr ⟨x,hx⟩)
  obtain ⟨i,hi⟩ := card_eq_one.mp hcard
  rw [hi]
  exact W.hs i (h.emb_sub t (hi ▸ mem_singleton_self i))

def leafE (D : Finset (Finset α)) (L : Finset α) : ℤ :=
  ((D.filter (fun T => T ⊆ L ∧ T.card = 2)).card : ℤ)

def radial (D : Finset (Finset α)) (c : α) (L : Finset α) : Prop :=
  ∀ i ∈ L, i ≠ c → ({c,i} : Finset α) ∈ D

def central (D : Finset (Finset α)) (c : α) (Q : Finset α) : Prop :=
  Q ∈ D ∧ radial D c Q ∧
  (∀ T ∈ D, T ⊆ Q → c ∉ T → T.card ≤ 2) ∧
  ∀ j ∈ Q, j ≠ c → ∃ T ∈ D, T ⊆ Q ∧ j ∉ T ∧ 4 ≤ T.card

def isolated (D : Finset (Finset α)) (c i : α) (Q : Finset α) : Prop :=
  ∀ T ∈ D, T ⊆ Q → c ∉ T ∨ i ∉ T

def top (D : Finset (Finset α)) (c : α) (Q : Finset α) (w : Bool) : Prop :=
  Q ∈ D ∧ ∃ i ∈ Q, i ≠ c ∧ ∀ T ∈ D, T ⊆ Q → i ∉ T →
    T.card ≤ 2 ∨ (w = true ∧ T.card = 3 ∧ c ∈ T)

def bottom (D : Finset (Finset α)) (c : α) (Q : Finset α) (w : Bool) : Prop :=
  ∀ T ∈ D, T ⊆ Q → T.card ≤ 3 ∨ (w = true ∧ T.card = 4 ∧ c ∈ T)

def bonus (D : Finset (Finset α)) (c : α) (Q : Finset α) : Prop :=
  Q ∈ D ∧ ∃ i ∈ Q, i ≠ c ∧ Q.erase i ∉ D ∧
    ∀ T ∈ D, T ⊆ Q.erase i → c ∉ T → T.card ≤ 2
def source (D : Finset (Finset α)) (c : α) (Q : Finset α) : Prop :=
  Q ∉ D ∧ (∃ i ∈ Q, i ≠ c ∧ Q.erase i ∉ D) ∧
    ∀ T ∈ D, T ⊆ Q → c ∉ T → T.card ≤ 3

def zed (D : Finset (Finset α)) (R Q : Finset α) (c : α) : ℕ :=
  if xs D R Q < 0 ∧ ee D Q c < 0 then 1 else 0
def entry (D : Finset (Finset α)) (R Q : Finset α) (c : α) (z : ℕ) :=
  vv (2 * xs D R Q - (z : ℤ) * ee D Q c)

lemma Window.e (W : Window D R c a Q b) : ee D Q c = EE b 0 := by
  obtain ⟨f,H,h0,-,rfl⟩ := W.enc
  rw [← h0]
  exact ee_code W.frame.fam H (by decide : 0 < 6) (W.sub (H.mem (by decide : 0 < 6)))

lemma Window.z (W : Window D R c a Q b) : zed D R Q c = discount b := by
  rw [zed,discount,W.val,W.e]
lemma Window.entry (W : Window D R c a Q b) (z : ℕ) : entry D R Q c z = vv (raw b z) := by
  rw [OMA.AllActive.entry,raw,W.val,W.e]

lemma Window.graph (W : Window D R c a Q b) : leafE D (Q.erase c) = edges b := by
  obtain ⟨f,H,h0,-,rfl⟩ := W.enc
  let L := (range 64).filter fun t => code D R Q f t = true ∧ leafB t = true
  have E : edges (code D R Q f) = (L.card : ℤ) := by
    have J : (L.card : ℤ) = ∑ _ ∈ L, (1:ℤ) := by simp
    rw [J,edges]
    unfold L
    rw [sum_filter]
    refine sum_congr rfl fun t _ => ?_
    cases code D R Q f t <;> cases leafB t <;> simp
  rw [E, leafE]
  congr 1
  symm
  refine card_bij (fun t _ => emb f t) ?_ ?_ ?_
  · intro t ht
    obtain ⟨ht',hc,hd⟩ := mem_filter.mp ht
    simp only [leafB,Bool.and_eq_true,Bool.not_eq_true',beq_iff'] at hd
    refine mem_filter.mpr ⟨(W.live H t).mp hc,subset_erase.mpr ⟨H.emb_sub t,?_⟩,?_⟩
    · rw [← h0,H.mem_emb (by decide : 0 < 6)]
      simp [hd]
    · rw [card_emb H (mem_range.mp ht'),hd.2]
  · intro t ht s hs e
    exact H.emb_inj (mem_range.mp (mem_filter.mp ht).1) (mem_range.mp (mem_filter.mp hs).1) e
  · intro T hT
    obtain ⟨hd,hq,hc⟩ := mem_filter.mp hT
    obtain ⟨hq,ha⟩ := subset_erase.mp hq
    obtain ⟨t,ht,et⟩ := H.emb_surj hq
    refine ⟨t,mem_filter.mpr ⟨mem_range.mpr ht,(W.live H t).mpr (et ▸ hd),?_⟩,et⟩
    simp only [leafB,Bool.and_eq_true,Bool.not_eq_true',beq_iff']
    refine ⟨?_,by rw [← card_emb H ht,et,hc]⟩
    rw [← Bool.not_eq_true,← H.mem_emb (by decide : 0 < 6),et,h0]
    exact ha

lemma two_ext {T : Finset α} (ht : T.card = 2) (hc : c ∈ T) :
    ∃ i ∈ T, i ≠ c ∧ T = {c,i} := by
  have h : (T.erase c).card = 1 := by rw [card_erase_of_mem hc,ht]
  obtain ⟨i,hi⟩ := card_eq_one.mp h
  have a : i ∈ T.erase c := hi.symm ▸ mem_singleton_self _
  exact ⟨i,(mem_erase.mp a).2,(mem_erase.mp a).1,by rw [← hi,insert_erase hc]⟩

lemma Window.withEdges (W : Window D R c a Q b) (ha : radial D c (Q.erase a)) :
    ∀ t < 64, cPair t = true → bt t 1 = false → b t = true := by
  obtain ⟨f,H,h0,h1,rfl⟩ := W.enc
  intro t ht e ha'
  simp only [cPair,Bool.and_eq_true,beq_iff'] at e
  have hc : c ∈ emb f t := by rw [← h0,H.mem_emb (by decide : 0 < 6)]; exact e.1
  have n : a ∉ emb f t := by rw [← h1,H.mem_emb (by decide : 1 < 6)]; simp [ha']
  obtain ⟨i,hi,hic,E⟩ := two_ext ((card_emb H ht).trans e.2) hc
  rw [W.live H,E]
  exact ha i (mem_erase.mpr ⟨fun h => n (h ▸ hi),H.emb_sub t hi⟩) hic

lemma Window.hub (W : Window D R c a Q b) (ha : radial D c Q) : hub b := by
  obtain ⟨f,H,h0,-,rfl⟩ := W.enc
  intro t ht e
  simp only [cPair,Bool.and_eq_true,beq_iff'] at e
  have hc : c ∈ emb f t := by rw [← h0,H.mem_emb (by decide : 0 < 6)]; exact e.1
  obtain ⟨i,hi,hic,E⟩ := two_ext ((card_emb H ht).trans e.2) hc
  rw [W.live H,E]
  exact ha i (H.emb_sub t hi) hic

lemma Window.star (W : Window D R c a Q b) (he : star b) : central D c Q := by
  obtain ⟨f,H,h0,-,rfl⟩ := W.enc
  obtain ⟨h63,ha,hm,hk⟩ := he
  have E : emb f 63 = Q := by
    rw [emb,show (range 6).filter (fun i => bt 63 i = true) = range 6 by decide,H.img]
  refine ⟨E ▸ (W.live H _).mp h63,?_,?_,?_⟩
  · intro i hi hic
    have hu : ({c,i} : Finset α) ⊆ Q := insert_subset (h0 ▸ H.mem (by decide : 0 < 6))
      (singleton_subset_iff.mpr hi)
    obtain ⟨t,ht,et⟩ := H.emb_surj hu
    rw [← et,← W.live H]
    refine ha t ht ?_
    simp only [cPair,Bool.and_eq_true,beq_iff',← H.mem_emb (by decide : 0 < 6),
      ← card_emb H ht,et,h0]
    simp [hic.symm]
  · intro T hd ht hn
    obtain ⟨t,ht,et⟩ := H.emb_surj ht
    rw [← et,card_emb H ht]
    exact hm t ht ((W.live H _).mpr (et ▸ hd)) (by
      rw [← Bool.not_eq_true, ← H.mem_emb (by decide : 0 < 6),et,h0]
      exact hn)
  · intro i hi hic
    obtain ⟨j,hj,rfl⟩ := H.ex hi
    have hj' : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr fun h => hic (h ▸ h0)
    obtain ⟨t,ht,hd,hn,hp⟩ := hk j hj hj'
    exact ⟨_,(W.live H _).mp hd,H.emb_sub t,by rw [H.mem_emb hj]; simp [hn],
      by rwa [card_emb H ht]⟩

end OMA.AllActive

namespace OMA.AllActive
open Finset
variable {α : Type*} [DecidableEq α]
variable {D : Finset (Finset α)} {R Q : Finset α} {c a : α} {b : ℕ → Bool}

lemma emb_all {f : ℕ → α} (H : En Q f) : emb f 63 = Q := by
  rw [emb,show (range 6).filter (fun i => bt 63 i = true) = range 6 by decide,H.img]

lemma emb_facet {f : ℕ → α} (H : En Q f) {j : ℕ} (hj : j < 6) :
    emb f (63 - 2 ^ j) = Q.erase (f j) := by
  refine H.ext (H.emb_sub _) (erase_subset _ _) fun i hi => ?_
  have L : ∀ i < 6, ∀ j < 6, bt (63 - 2 ^ j) i = true ↔ i ≠ j := by decide +kernel
  rw [H.mem_emb hi,L i hi j hj,mem_erase]
  exact ⟨fun h => ⟨fun e => h (H.inj i hi j hj e),H.mem hi⟩,fun h e => h.1 (congrArg f e)⟩

lemma Window.top_of (W : Window D R c a Q b) (w : Bool)
    (he : b 63 = true ∧ ∃ j < 6, 1 ≤ j ∧ ∀ t < 64, b t = true → bt t j = false →
      pc t ≤ 2 ∨ (w = true ∧ pc t = 3 ∧ bt t 0 = true)) : top D c Q w := by
  obtain ⟨f,H,h0,-,rfl⟩ := W.enc
  obtain ⟨h63,j,hj,h1,h⟩ := he
  refine ⟨emb_all H ▸ (W.live H _).mp h63,f j,H.mem hj,?_,?_⟩
  · intro e
    have := H.inj j hj 0 (by decide) (e.trans h0.symm)
    omega
  · intro T hd ht hn
    obtain ⟨t,ht,et⟩ := H.emb_surj ht
    have N : bt t j = false := by rw [← Bool.not_eq_true,← H.mem_emb hj,et]; exact hn
    rw [← et,card_emb H ht,← h0,H.mem_emb (by decide : 0 < 6)]
    exact h t ht ((W.live H _).mpr (et ▸ hd)) N

lemma Window.exposed (W : Window D R c a Q b) (he : external b) : top D c Q false := by
  apply W.top_of
  simpa [external] using he

lemma Window.halo (W : Window D R c a Q b) (he : halo b) : top D c Q true := by
  apply W.top_of
  simpa [OMA.AllActive.halo] using he

lemma Window.bonus (W : Window D R c a Q b) (he : rich b) : bonus D c Q := by
  obtain ⟨f,H,h0,-,rfl⟩ := W.enc
  obtain ⟨h63,j,hj,h1,hj',-,h⟩ := he
  refine ⟨emb_all H ▸ (W.live H _).mp h63,f j,H.mem hj,?_,?_,?_⟩
  · intro e
    have := H.inj j hj 0 (by decide) (e.trans h0.symm)
    omega
  · rw [← emb_facet H hj,← W.live H]
    simp [hj']
  · intro T hd hu hn
    obtain ⟨ht,hm⟩ := subset_erase.mp hu
    obtain ⟨t,ht,et⟩ := H.emb_surj ht
    rw [← et,card_emb H ht]
    exact h t ht (by rw [← Bool.not_eq_true,← H.mem_emb hj,et]; exact hm)
      (by rw [← Bool.not_eq_true,← H.mem_emb (by decide : 0 < 6),et,h0];exact hn)
      ((W.live H _).mpr (et ▸ hd))

lemma Window.isolated (W : Window D R c a Q b) (he : isolated D c a Q) : apart b := by
  obtain ⟨f,H,h0,h1,rfl⟩ := W.enc
  intro t ht hd
  have E := he _ ((W.live H t).mp hd) (H.emb_sub _)
  rw [← h0,← h1,H.mem_emb (by decide : 0 < 6),H.mem_emb (by decide : 1 < 6)] at E
  simpa using E

lemma Window.thin (W : Window D R c a Q b)
    (he : ∀ T ∈ D, T ⊆ Q → c ∉ T → T.card ≤ 3) : thin b := by
  obtain ⟨f,H,h0,-,rfl⟩ := W.enc
  intro t ht hd hn
  have E := he _ ((W.live H t).mp hd) (H.emb_sub _) (by
    rw [← h0,H.mem_emb (by decide : 0 < 6)]
    simp [hn])
  rwa [card_emb H ht] at E

lemma Window.light (W : Window D R c a Q b) (he : bottom D c Q false) : light b := by
  obtain ⟨f,H,h0,-,rfl⟩ := W.enc
  intro t ht hd
  have E := he _ ((W.live H t).mp hd) (H.emb_sub _)
  simpa [card_emb H ht] using E

lemma Window.short (W : Window D R c a Q b) (U : radial D c Q) (he : bottom D c Q true)
    (z) (hz : z < 2) : 40 ≤ raw b z := by
  refine W.ready.short (W.hub U) ?_ z hz
  obtain ⟨f,H,h0,-,rfl⟩ := W.enc
  intro t ht hd
  have E := he _ ((W.live H t).mp hd) (H.emb_sub _)
  rw [card_emb H ht,← h0,H.mem_emb (by decide : 0 < 6)] at E
  exact E.imp_right fun h => ⟨h.2.2,h.2.1.le⟩

lemma Window.supply (W : Window D R c a Q b) (U : radial D c Q)
    (F : Q ∉ D) (G : Q.erase a ∉ D) (H : ∀ T ∈ D, T ⊆ Q → c ∉ T → T.card ≤ 3) :
    8 + 4 * leafE D (Q.erase c) ≤ 2 * xs D R Q ∧
      32 ≤ 2 * xs D R Q - ee D Q c := by
  rw [W.graph,W.val,W.e]
  have E := W.ready.donor (W.hub U) (W.thin H)
  have N : b 63 = false ∧ b 61 = false := by
    obtain ⟨f,A,h0,h1,rfl⟩ := W.enc
    rw [← Bool.not_eq_true,← Bool.not_eq_true,W.live A,W.live A,emb_all A]
    have K : emb f 61 = Q.erase a := (emb_facet A (by decide : 1 < 6)).trans (by rw [h1])
    rw [K]
    exact ⟨F,G⟩
  simpa [raw] using E N.1 N.2

end OMA.AllActive

namespace OMA.AllActive
open Finset
variable {α : Type*} [DecidableEq α]

structure Arena (D : Finset (Finset α)) (R : Finset α) (c : α) (U : Finset α)
    (ι : α → α) : Prop where
  fam : Fam D R
  live : ∀ i ∈ U, {i} ∈ D
  inv : ∀ i ∈ U \ {c}, ι i ∈ U \ {c} ∧ ι (ι i) = i

def space [Fintype α] (c : α) (U : Finset α) (ι : α → α) :=
  (((univ : Finset α).powersetCard 6) ×ˢ ((univ : Finset α).powersetCard 6)).filter
    (fun q : Finset α × Finset α => q.1 ∩ q.2 = {c} ∧ q.1 ∪ q.2 = U ∧
      ∀ i ∈ U \ {c}, (i ∈ q.1 ↔ ι i ∉ q.1))

lemma permute_sum {β : Type*} {A : Finset β} (τ : β → β) (h : ∀ q ∈ A, τ q ∈ A)
    (ht : ∀ q, τ (τ q) = q) (f : β → ℤ) :
    ∑ q ∈ A, f (τ q) = ∑ q ∈ A, f q :=
  sum_nbij' τ τ h h (fun q _ => ht q) (fun q _ => ht q) (fun _ _ => rfl)

variable {D : Finset (Finset α)} {R U : Finset α} {c : α} {ι : α → α}
variable {q r : Finset α × Finset α}

lemma Hf.common (h : Hf {c} U ι q) : c ∈ q.1 ∧ c ∈ q.2 :=
  mem_inter.mp (h.2.2.1.symm ▸ mem_singleton_self _)
lemma Hf.subset (h : Hf {c} U ι q) : q.1 ⊆ U := by
  rw [← h.2.2.2.1]
  exact subset_union_left
lemma Hf.five (h : Hf {c} U ι q) : (q.1.erase c).card = 5 := by
  rw [card_erase_of_mem h.common.1,h.1]
lemma Hf.leaves (h : Hf {c} U ι q) : q.1.erase c ⊆ U \ {c} := by
  intro i hi
  obtain ⟨hn,hm⟩ := mem_erase.mp hi
  exact mem_sdiff.mpr ⟨h.subset hm,mt mem_singleton.mp hn⟩
lemma Hf.fixed (h : Hf {c} U ι q) (k : Hf {c} U ι r) (e : q.1 = r.1) : q = r := by
  refine Prod.ext e ?_
  ext i
  by_cases hi : i ∈ U
  · by_cases eq : i = c
    · subst i; simp [h.common.2,k.common.2]
    have hi' : i ∈ U \ {c} := mem_sdiff.mpr ⟨hi,mt mem_singleton.mp eq⟩
    rw [h.not2 hi',k.not2 hi',e]
  · have L : i ∉ q.2 := fun a => hi (h.2.2.2.1 ▸ mem_union_right _ a)
    have M : i ∉ r.2 := fun a => hi (k.2.2.2.1 ▸ mem_union_right _ a)
    simp [L,M]

lemma Hf.flip_eq (h : Hf {c} U ι q) {i : α} (hi : i ∈ q.1.erase c) :
    (tf i (ι i) q).1 = insert (ι i) (q.1.erase i) := by
  have H := (mem_erase.mp hi).2
  have E := (h.2.2.2.2 i (h.leaves hi)).mp H
  rw [tf,fl,Equiv.swap_comm]
  exact fl_eq H E

lemma Hf.full_flip (h : Hf {c} U ι q) {i : α} (hi : i ∈ q.1.erase c)
    {T : Finset α} (ht : T ⊆ (tf i (ι i) q).1) :
    i ∉ q.1 ∩ T ∧ T.card ≤ (q.1 ∩ T).card + 1 := by
  have H := (mem_erase.mp hi).2
  have E := (h.2.2.2.2 i (h.leaves hi)).mp H
  rw [h.flip_eq hi] at ht
  constructor
  · intro hm
    rcases mem_insert.mp (ht (mem_inter.mp hm).2) with e|e
    · exact E (e ▸ H)
    · exact (mem_erase.mp e).1 rfl
  · have K : T ⊆ insert (ι i) (q.1 ∩ T) := by
      intro x hx
      exact mem_insert.mpr ((mem_insert.mp (ht hx)).imp_right fun a =>
        mem_inter.mpr ⟨(mem_erase.mp a).2,hx⟩)
    exact (card_le_card K).trans (card_insert_le _ _)

lemma Arena.windowAt (A : Arena D R c U ι) (h : Hf {c} U ι q) {a} (ha : a ∈ q.1)
    (hc : a ≠ c) : ∃ b, Window D R c a q.1 b := by
  have F : Frame D R c a := ⟨A.fam,hc.symm⟩
  exact F.window h.1 (insert_subset h.common.1 (singleton_subset_iff.mpr ha))
    fun i hi => A.live i (h.subset hi)

lemma Arena.window (A : Arena D R c U ι) (h : Hf {c} U ι q) :
    ∃ a b, Window D R c a q.1 b := by
  obtain ⟨a,ha⟩ := card_pos.mp (h.five.symm ▸ (by decide : 0 < 5))
  exact ⟨a,A.windowAt h (mem_erase.mp ha).2 (mem_erase.mp ha).1⟩

lemma Arena.radial (_A : Arena D R c U ι) (h : Hf {c} U ι q) (hu : radial D c U) :
    radial D c q.1 := fun i hi => hu i (h.subset hi)

lemma zed_lt (D : Finset (Finset α)) (R Q : Finset α) (c : α) : zed D R Q c < 2 := by
  unfold zed; split <;> decide

lemma graph_nn (D : Finset (Finset α)) (L : Finset α) : 0 ≤ leafE D L := by
  unfold leafE
  positivity

variable [Fintype α]

lemma in_space : q ∈ space c U ι ↔ Hf {c} U ι q := by
  simp [space,Hf,mem_powersetCard,and_assoc]

lemma Arena.flip (G : Arena D R c U ι) (h : q ∈ space c U ι) {i : α}
    (hi : i ∈ U \ {c}) : tf i (ι i) q ∈ space c U ι :=
  in_space.mpr ((in_space.mp h).flip G.inv hi)
lemma Arena.swap (G : Arena D R c U ι) (h : q ∈ space c U ι) : q.swap ∈ space c U ι :=
  in_space.mpr ((in_space.mp h).swap G.inv)

lemma Arena.payout (G : Arena D R c U ι) (f : Finset α × Finset α → ℤ) :
    (∑ q ∈ space c U ι, ∑ i ∈ q.1.erase c, f (tf i (ι i) q)) =
    ∑ q ∈ space c U ι, 5 * f q := by
  let A := space c U ι
  let V := U \ {c}
  have E (i) (hi : i ∈ V) :
      ∑ q ∈ A, (if i ∈ q.1 then f (tf i (ι i) q) else 0) =
      ∑ q ∈ A, (if i ∉ q.1 then f q else 0) := by
    rw [← permute_sum (A := A) (tf i (ι i)) (fun _ hq => G.flip hq hi) (tf_tf i (ι i))
      (fun q => if i ∈ q.1 then f (tf i (ι i) q) else 0)]
    refine sum_congr rfl fun q hq => ?_
    have N : i ∈ (tf i (ι i) q).1 ↔ i ∉ q.1 := by
      rw [tf,mem_fl_left,(in_space.mp hq).2.2.2.2 i hi,not_not]
    simp only [N,tf_tf]
  have M := sum_congr (rfl : V = V) E
  rw [sum_comm, sum_comm (s := V)] at M
  refine Eq.trans ?_ (M.trans ?_)
  · refine sum_congr rfl fun q hq => ?_
    have e : V.filter (fun i => i ∈ q.1) = q.1.erase c := by
      ext i
      simp only [mem_filter,mem_erase]
      exact ⟨fun h => ⟨mt mem_singleton.mpr (mem_sdiff.mp h.1).2,h.2⟩,
        fun h => ⟨(in_space.mp hq).leaves (mem_erase.mpr h),h.2⟩⟩
    rw [← sum_filter,e]
  · refine sum_congr rfl fun q hq => ?_
    have e : V.filter (fun i => i ∉ q.1) = q.2.erase c := by
      ext i
      simp only [mem_filter,mem_erase]
      exact ⟨fun h => ⟨mt mem_singleton.mpr (mem_sdiff.mp h.1).2,
          ((in_space.mp hq).not2 h.1).mpr h.2⟩,
        fun h => by
          have K := ((in_space.mp hq).swap G.inv).leaves (mem_erase.mpr h)
          exact ⟨K, ((in_space.mp hq).not2 K).mp h.2⟩⟩
    rw [← sum_filter,e,sum_const,((in_space.mp hq).swap G.inv).five,nsmul_eq_mul]
    norm_num
end OMA.AllActive

namespace OMA.AllActive
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]
variable {D : Finset (Finset α)} {R U : Finset α} {c : α} {ι : α → α}
variable {q r : Finset α × Finset α}

noncomputable def flag (P : Prop) : ℤ := if P then 1 else 0
lemma flag_nn (P) : 0 ≤ flag P := by unfold flag; split <;> decide
lemma flag_le (P) : flag P ≤ 1 := by unfold flag; split <;> decide
lemma flag_on {P} (h : P) : flag P = 1 := if_pos h
lemma flag_off {P} (h : ¬ P) : flag P = 0 := if_neg h
lemma sum_flag {β : Type*} (Z : Finset β) (P : β → Prop) :
    ∑ x ∈ Z, flag (P x) = ((Z.filter P).card : ℤ) := by
  have E : ((Z.filter P).card : ℤ) = ∑ _ ∈ Z.filter P, (1:ℤ) := by simp
  rw [E,sum_filter]; rfl

def exposes (D : Finset (Finset α)) (c i : α) (Q : Finset α) (w : Bool) : Prop :=
  Q ∈ D ∧ i ∈ Q.erase c ∧ ∀ T ∈ D, T ⊆ Q → i ∉ T →
    T.card ≤ 2 ∨ (w = true ∧ T.card = 3 ∧ c ∈ T)

lemma Arena.down (A : Arena D R c U ι) (h : Hf {c} U ι q) {i w}
    (hi : exposes D c i q.1 w) : bottom D c (tf i (ι i) q).1 w := by
  intro T hd ht
  obtain ⟨hn,hc⟩ := h.full_flip hi.2.1 ht
  rcases hi.2.2 _ (A.fam.cl _ hi.1 _ hd) inter_subset_left hn with a|⟨a,b,t⟩
  · left; omega
  by_cases k : T.card ≤ 3
  · exact Or.inl k
  exact Or.inr ⟨a,by omega,(mem_inter.mp t).2⟩

lemma Arena.injection (A : Arena D R c U ι) (h : Hf {c} U ι q) (g : Hf {c} U ι r)
    {i j w} (hi : exposes D c i q.1 w) (hj : exposes D c j r.1 w)
    (e : tf i (ι i) q = tf j (ι j) r) : q = r := by
  by_cases he : i = j
  · subst j
    rw [← tf_tf i (ι i) q,e,tf_tf]
  exfalso
  have E : insert (ι i) (q.1.erase i) = insert (ι j) (r.1.erase j) := by
    rw [← h.flip_eq hi.2.1,← g.flip_eq hj.2.1,e]
  have Ni : i ∉ r.1 := by
    intro K
    have H : i ∈ insert (ι j) (r.1.erase j) :=
      mem_insert_of_mem (mem_erase.mpr ⟨he,K⟩)
    rw [← E] at H
    rcases mem_insert.mp H with f|f
    · have M := (mem_erase.mp hi.2.1).2
      exact (h.2.2.2.2 _ (h.leaves hi.2.1)).mp M (f ▸ M)
    exact (mem_erase.mp f).1 rfl
  have K : (q.1 ∩ r.1).card ≤ 3 := by
    have x := hi.2.2 _ (A.fam.cl _ hi.1 _ hj.1) inter_subset_left fun k => Ni (mem_inter.mp k).2
    rcases x with a|⟨-,b,-⟩ <;> omega
  have L : (q.1.erase i).erase (ι j) ⊆ q.1 ∩ r.1 := by
    intro x hx
    obtain ⟨xn,xq⟩ := mem_erase.mp hx
    have M : x ∈ insert (ι i) (q.1.erase i) := mem_insert_of_mem xq
    rw [E] at M
    exact mem_inter.mpr ⟨(mem_erase.mp xq).2,
      (mem_erase.mp ((mem_insert.mp M).resolve_left xn)).2⟩
  have B := (card_le_card L).trans K
  have C : (q.1.erase i).card = 5 := by rw [card_erase_of_mem (mem_erase.mp hi.2.1).2,h.1]
  by_cases H : ι j ∈ q.1.erase i
  · rw [card_erase_of_mem H,C] at B; omega
  · rw [erase_eq_of_notMem H,C] at B; omega

lemma Arena.donate (A : Arena D R c U ι) (h : Hf {c} U ι q) (B : bonus D c q.1) :
    ∃ i ∈ q.1.erase c, source D c (tf i (ι i) q).1 := by
  obtain ⟨hq,i,hi,hc,hn,M⟩ := B
  have I : i ∈ q.1.erase c := mem_erase.mpr ⟨hc,hi⟩
  have notin := (h.2.2.2.2 _ (h.leaves I)).mp hi
  have V : (tf i (ι i) q).1.erase (ι i) = q.1.erase i := by
    rw [h.flip_eq I,erase_insert (by simp [notin])]
  refine ⟨i,I,?_,⟨ι i,?_,?_,V ▸ hn⟩,?_⟩
  · intro d
    have E : q.1 ∩ (tf i (ι i) q).1 = q.1.erase i := by
      rw [h.flip_eq I,inter_insert_of_notMem notin,inter_eq_right.mpr (erase_subset _ _)]
    exact hn (E ▸ A.fam.cl _ hq _ d)
  · rw [h.flip_eq I]; exact mem_insert_self _ _
  · exact mt mem_singleton.mpr (mem_sdiff.mp (A.inv _ (h.leaves I)).1).2
  · intro T hd ht hc
    obtain ⟨hm,hk⟩ := h.full_flip I ht
    have L := M _ (A.fam.cl _ hq _ hd) (subset_erase.mpr ⟨inter_subset_left,hm⟩)
      fun k => hc (mem_inter.mp k).2
    omega

variable [Fintype α]
lemma Arena.flow (A : Arena D R c U ι) (w) :
    (∑ q ∈ space c U ι, flag (top D c q.1 w)) ≤
      ∑ q ∈ space c U ι, flag (bottom D c q.1 w) := by
  rw [sum_flag (space c U ι) (fun q => top D c q.1 w),sum_flag (space c U ι) (fun q => bottom D c q.1 w)]
  let X := (space c U ι).filter (fun q => top D c q.1 w)
  have pick : ∀ q ∈ X, ∃ i, exposes D c i q.1 w := by
    intro q hq
    obtain ⟨hd,i,hi,hc,k⟩ := (mem_filter.mp hq).2
    exact ⟨i,hd,mem_erase.mpr ⟨hc,hi⟩,k⟩
  choose i hi using pick
  let f := fun q (h : q ∈ X) => tf (i q h) (ι (i q h)) q
  refine Int.ofNat_le.mpr (card_le_card_of_injOn ?_ ?_ ?_)
  · exact fun q => if h : q ∈ X then f q h else q
  · intro q hq
    change q ∈ X at hq
    change (if h : q ∈ X then f q h else q) ∈ _
    rw [dif_pos hq]
    have K := (mem_filter.mp hq).1
    have H := in_space.mp K
    exact mem_filter.mpr ⟨A.flip K (H.leaves (hi q hq).2.1),A.down H (hi q hq)⟩
  · intro q hq r hr e
    change q ∈ X at hq
    change r ∈ X at hr
    simp only [dif_pos hq,dif_pos hr] at e
    exact A.injection (in_space.mp (mem_filter.mp hq).1) (in_space.mp (mem_filter.mp hr).1)
      (hi q hq) (hi r hr) e

lemma Arena.dividend (A : Arena D R c U ι) :
    (∑ q ∈ space c U ι, flag (bonus D c q.1)) ≤
      ∑ q ∈ space c U ι, 5 * flag (source D c q.1) := by
  rw [← A.payout (fun q => flag (source D c q.1))]
  refine sum_le_sum fun q hq => ?_
  by_cases H : bonus D c q.1
  · obtain ⟨i,hi,k⟩ := A.donate (in_space.mp hq) H
    rw [flag_on H,← flag_on k]
    exact single_le_sum (f := fun i => flag (source D c (tf i (ι i) q).1))
      (fun _ _ => flag_nn _) hi
  · rw [flag_off H]
    exact sum_nonneg fun _ _ => flag_nn _

end OMA.AllActive

namespace OMA.AllActive
open Finset
variable {α : Type*} [DecidableEq α]
variable {D : Finset (Finset α)} {R U Q : Finset α} {c : α} {ι : α → α}
variable {q : Finset α × Finset α}

noncomputable def paid (D : Finset (Finset α)) (R Q : Finset α) (c : α) (z : ℕ) : ℤ :=
  2 * entry D R Q c z + 16 * (flag (top D c Q true) - flag (bottom D c Q true)) +
    3 * flag (bonus D c Q) - 15 * flag (source D c Q)
def tariff (e : ℤ) (x z : ℕ) : ℤ :=
  if z = 1 then lev e else if x = 1 then -24 + 8 * e else due e

lemma f_lower {T : Prop} {u : Bool} (k : u = true → T) (n : ℤ) (hn : 0 ≤ n) :
    (if u then n else 0) ≤ n * flag T := by
  split
  · rw [flag_on (k ‹_›),mul_one]
  exact mul_nonneg hn (flag_nn _)

lemma Arena.paid_rate (A : Arena D R c U ι) (h : Hf {c} U ι q) (H : OMA.AllActive.radial D c U)
    (z) (hz : z < 2) :
    tariff (leafE D (q.1.erase c)) (zed D R q.1 c) z ≤ paid D R q.1 c z ∧
    (zed D R q.1 c = 1 → leafE D (q.1.erase c) ≤ 2) := by
  obtain ⟨a,b,W⟩ := A.window h
  have K := A.radial h H
  have B := W.hub K
  have M := W.ready
  have E := graph_nn D (q.1.erase c)
  have L := due_b (leafE D (q.1.erase c))
  have J := lev_b (leafE D (q.1.erase c))
  have F := flag_nn (top D c q.1 true)
  have G := flag_nn (bonus D c q.1)
  have Z : 0 ≤ xs D R q.1 → zed D R q.1 c = 0 := by
    intro hx; simp [zed, not_lt.mpr hx]
  rw [paid]
  by_cases hb : bottom D c q.1 true
  · have T := W.short K hb z hz
    have X := W.short K hb 0 (by decide)
    have hx : 0 ≤ xs D R q.1 := by rw [W.val]; simp [raw] at X; omega
    rw [Z hx,tariff,if_neg (by decide : ¬(0:ℕ) = 1),W.entry,flag_on hb]
    have := flag_le (source D c q.1)
    constructor
    · unfold vv
      split <;> omega
    · simp
  rw [flag_off hb]
  by_cases hs : source D c q.1
  · obtain ⟨n,⟨j,hj,hc,hj'⟩,s⟩ := hs
    obtain ⟨d,V⟩ := A.windowAt h hj hc
    obtain ⟨l,r⟩ := V.supply K n hj' s
    have hx : 0 ≤ xs D R q.1 := by omega
    have hs' : source D c q.1 := ⟨n,⟨j,hj,hc,hj'⟩,s⟩
    rw [Z hx,tariff,if_neg (by decide : ¬(0:ℕ) = 1), flag_on hs']
    refine ⟨?_,by simp⟩
    interval_cases z
    · simp only [entry,Nat.cast_zero,zero_mul,sub_zero,if_neg (by decide : ¬(0:ℕ) = 1)]
      by_cases e : leafE D (q.1.erase c) = 0
      · rw [e,show due 0 = 0 by decide]
        unfold vv; omega
      unfold vv
      omega
    · simp only [entry,Nat.cast_one,one_mul]
      unfold vv; omega
  rw [flag_off hs,W.entry,W.z,W.graph]
  have C := f_lower (T := top D c q.1 true) (u := fHalo b)
    (fun u => W.halo ((halo_eq b).mp u)) 8 (by decide)
  have P := f_lower (T := bonus D c q.1) (u := fRich b)
    (fun u => W.bonus ((rich_eq b).mp u)) 3 (by decide)
  rcases lt_or_ge (total b) 0 with hx|hx
  · obtain ⟨w,e,s,v⟩ := (M.stars hx).2.2 B
    have d : discount b = 1 := if_pos ⟨hx,w⟩
    rw [d,tariff,if_pos rfl]
    rw [W.graph] at J
    refine ⟨?_,fun _ => e⟩
    interval_cases z
    · rw [if_neg (by decide : ¬(0:ℕ) = 1)]
      omega
    · rw [if_pos rfl]
      omega
  · have d : discount b = 0 := by simp [discount,not_lt.mpr hx]
    rw [d,tariff,if_neg (by decide : ¬(0:ℕ) = 1)]
    refine ⟨?_,by simp⟩
    interval_cases z
    · rw [if_neg (by decide : ¬(0:ℕ) = 1)]
      have := M.plain B hx
      omega
    · rw [if_pos rfl]
      have := M.opposite B
      omega

lemma price_pair (e f : ℤ) (x y : ℕ) (hx : x = 1 → e ≤ 2) :
    price e f ≤ tariff e x y + tariff f y x := by
  rw [price,tariff,tariff]
  by_cases X : x = 1
  · rw [if_pos X,if_pos X]
    by_cases Y : y = 1
    · rw [if_pos Y]
      have E : lev e = 24 := if_neg (by have := hx X;omega)
      have := lev_b f
      have := due_b e
      have := due_b f
      omega
    rw [if_neg Y]
    omega
  rw [if_neg X,if_neg X]
  split <;> omega

lemma Arena.paid_pair (A : Arena D R c U ι) (h : Hf {c} U ι q) (H : OMA.AllActive.radial D c U) :
    price (leafE D (q.1.erase c)) (leafE D (q.2.erase c)) ≤
      paid D R q.1 c (zed D R q.2 c) + paid D R q.2 c (zed D R q.1 c) := by
  obtain ⟨K,L⟩ := A.paid_rate h H _ (zed_lt _ _ q.2 _)
  obtain ⟨M,-⟩ := A.paid_rate (h.swap A.inv) H _ (zed_lt _ _ q.1 _)
  exact (price_pair _ _ _ _ L).trans (add_le_add K M)

end OMA.AllActive

namespace OMA.AllActive
open Finset
variable {α : Type*} [DecidableEq α]
variable {D : Finset (Finset α)} {R U Q : Finset α} {c : α} {ι : α → α}
variable {q : Finset α × Finset α}

noncomputable def adjusted (D : Finset (Finset α)) (R Q : Finset α) (c : α) (z : ℕ) :=
  entry D R Q c z + 16 * (flag (top D c Q false) - flag (bottom D c Q false))

lemma Arena.tiny (A : Arena D R c U ι) (h : Hf {c} U ι q) (L : bottom D c q.1 false)
    (z) (hz : z < 2) : 12 ≤ adjusted D R q.1 c z := by
  obtain ⟨a,b,W⟩ := A.window h
  have E := W.ready.tiny (W.light L) z hz
  rw [adjusted,W.entry,flag_on L]
  have F := flag_nn (top D c q.1 false)
  unfold vv
  omega

lemma Arena.rates (A : Arena D R c U ι) (h : Hf {c} U ι q) :
    (-12 ≤ adjusted D R q.1 c 0 ∧ -12 ≤ adjusted D R q.1 c 1) ∧
    ((central D c q.1 ∧ zed D R q.1 c = 1 ∧ 12 ≤ adjusted D R q.1 c 1) ∨
    (0 ≤ adjusted D R q.1 c 0 ∧ (zed D R q.1 c = 1 →
      12 ≤ adjusted D R q.1 c 0 ∧ 12 ≤ adjusted D R q.1 c 1))) := by
  obtain ⟨a,b,W⟩ := A.window h
  by_cases L : bottom D c q.1 false
  · have := A.tiny h L 0 (by decide)
    have := A.tiny h L 1 (by decide)
    exact ⟨by omega,Or.inr (by omega)⟩
  rw [adjusted,adjusted,flag_off L,W.entry,W.entry,W.z]
  have F := flag_nn (top D c q.1 false)
  rcases lt_or_ge (total b) 0 with k|k
  · obtain ⟨s,o,-⟩ := W.ready.stars k
    rcases o with ⟨p,t,u⟩|⟨p,t,u⟩
    · rw [flag_on (W.exposed p)]
      by_cases J : EE b 0 < 0
      · simp only [if_pos J] at t u
        exact ⟨by omega,Or.inr (by omega)⟩
      · simp only [if_neg J] at t u
        rw [show discount b = 0 by simp [discount,J]]
        exact ⟨by omega,Or.inr (by omega)⟩
    · have X : -12 ≤ vv (raw b 0) := vv_low (by simp [raw]; omega)
      have V : discount b = 1 := if_pos ⟨k,t⟩
      exact ⟨by omega,Or.inl ⟨W.star p,V,by omega⟩⟩
  · have T := W.ready.base k
    have X : 0 ≤ vv (raw b 0) := vv_nonneg (by simp [raw]; omega)
    have Y : -12 ≤ vv (raw b 1) := vv_low (by omega)
    have V : discount b = 0 := by simp [discount,not_lt.mpr k]
    exact ⟨by omega,Or.inr (by omega)⟩

lemma Arena.low (A : Arena D R c U ι) (h : Hf {c} U ι q) (z) (hz : z < 2) :
    -12 ≤ adjusted D R q.1 c z := by
  have E := (A.rates h).1
  interval_cases z <;> omega

lemma Arena.separate (A : Arena D R c U ι) (h : Hf {c} U ι q)
    {j} (hj : j ∈ q.1) (hc : j ≠ c) (J : isolated D c j q.1) (z) (hz : z < 2) :
    12 ≤ adjusted D R q.1 c z := by
  by_cases L : bottom D c q.1 false
  · exact A.tiny h L z hz
  obtain ⟨b,W⟩ := A.windowAt h hj hc
  have E := W.ready.sep (W.isolated J) z hz
  have F := flag_nn (top D c q.1 false)
  rw [adjusted,flag_off L,W.entry]
  unfold vv
  omega

noncomputable def joint (D : Finset (Finset α)) (R : Finset α) (c : α)
    (q : Finset α × Finset α) :=
  adjusted D R q.1 c (zed D R q.2 c) + adjusted D R q.2 c (zed D R q.1 c)

lemma joint_swap (D : Finset (Finset α)) (R : Finset α) (c : α)
    (q : Finset α × Finset α) : joint D R c q.swap = joint D R c q := add_comm _ _

lemma Arena.deficit (A : Arena D R c U ι) (h : Hf {c} U ι q) (hn : joint D R c q < 0) :
    central D c q.1 ∨ central D c q.2 := by
  have H := A.rates h
  have G := A.rates (h.swap A.inv)
  dsimp only at G
  rcases H.2 with ⟨k,-⟩|L
  · exact Or.inl k
  rcases G.2 with ⟨k,-⟩|M
  · exact Or.inr k
  unfold joint at hn
  have e := zed_lt D R q.1 c
  have f := zed_lt D R q.2 c
  have X : zed D R q.1 c = 0 ∨ zed D R q.1 c = 1 := by omega
  have Y : zed D R q.2 c = 0 ∨ zed D R q.2 c = 1 := by omega
  rcases X with a|a <;> rcases Y with b|b <;> rw [a,b] at hn <;> omega

end OMA.AllActive

namespace OMA.AllActive
open Finset
variable {α : Type*} [DecidableEq α]
variable {D : Finset (Finset α)} {R U Q : Finset α} {c : α} {ι : α → α}
variable {q : Finset α × Finset α}

/-- A missing pair {c,j} forces a large positive neighbour of every negative pair. -/
lemma Arena.move (A : Arena D R c U ι) (h : Hf {c} U ι q) {j}
    (hj : j ∈ U \ {c}) (hm : ({c,j} : Finset α) ∉ D)
    (hn : joint D R c q < 0) (X : central D c q.1) :
    24 ≤ joint D R c (tf j (ι j) q) := by
  obtain ⟨hd,ha,hk,hl⟩ := X
  have hc : j ≠ c := mt mem_singleton.mpr (mem_sdiff.mp hj).2
  have nj : j ∉ q.1 := fun k => hm (ha j k hc)
  have hy : j ∈ q.2 := (h.not2 hj).mpr nj
  have hi : ι j ∈ q.1 := by by_contra he; exact nj ((h.2.2.2.2 _ hj).mpr he)
  have ni : ι j ≠ c := mt mem_singleton.mpr (mem_sdiff.mp (A.inv j hj).1).2
  have Y : ¬isolated D c j q.2 := by
    intro N
    have H := A.separate (h.swap A.inv) hy hc N _ (zed_lt D R q.1 c)
    have G := A.low h _ (zed_lt D R q.2 c)
    unfold joint at hn
    dsimp only at H
    omega
  unfold isolated at Y
  push Not at Y
  obtain ⟨T,ht,tq,ct,jt⟩ := Y
  let r := tf j (ι j) q
  have g : Hf {c} U ι r := h.flip A.inv hj
  have E : r.1 = insert j (q.1.erase (ι j)) := fl_eq hi nj
  have J : j ∈ r.1 := by rw [E];exact mem_insert_self _ _
  have K : r.1.erase j = q.1.erase (ι j) := by rw [E,erase_insert (by simp [nj])]
  obtain ⟨b,W⟩ := A.windowAt g J hc
  have P : isolated D c j r.1 := by
    intro S hs sq
    by_contra! L
    have eq : S ∩ T = ({c,j} : Finset α) := by
      refine Subset.antisymm ?_ (insert_subset (mem_inter.mpr ⟨L.1,ct⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨L.2,jt⟩)))
      intro x hx
      obtain ⟨xs,xt⟩ := mem_inter.mp hx
      have m := sq xs
      rw [E] at m
      rcases mem_insert.mp m with u|u
      · exact mem_insert.mpr (Or.inr (mem_singleton.mpr u))
      have a : x ∈ q.1 ∩ q.2 := mem_inter.mpr ⟨(mem_erase.mp u).2,tq xt⟩
      rw [h.2.2.1,mem_singleton] at a
      exact mem_insert.mpr (Or.inl a)
    exact hm (eq ▸ A.fam.cl S hs T ht)
  have B : OMA.AllActive.radial D c (r.1.erase j) := by
    rw [K]
    exact fun i k => ha i (mem_erase.mp k).2
  have s (S) (hs : S ∈ D) (sq : S ⊆ r.1) (nc : c ∉ S) : S.card ≤ 3 := by
    have m : S.erase j ⊆ q.1 := by
      exact (erase_subset_erase j sq).trans (K ▸ erase_subset _ _)
    have L := hk _ (A.fam.cl _ hd _ hs) inter_subset_left fun k => nc (mem_inter.mp k).2
    have M := (card_le_card (show S.erase j ⊆ q.1 ∩ S from subset_inter m (erase_subset _ _))).trans L
    by_cases J : j ∈ S
    · rw [card_erase_of_mem J] at M; omega
    · rw [erase_eq_of_notMem J] at M; omega
  have N : ¬bottom D c r.1 false := by
    obtain ⟨S,hs,sq,hn,hp⟩ := hl _ hi ni
    have L : S ⊆ r.1.erase j := by rw [K]; exact subset_erase.mpr ⟨sq,hn⟩
    intro M
    have a := M S hs (L.trans (erase_subset _ _))
    simp at a
    omega
  have V := W.ready.boost (W.isolated P) (W.thin s) (W.withEdges B) _ (zed_lt D R r.2 c)
  have G := A.low (g.swap A.inv) _ (zed_lt D R r.1 c)
  change 24 ≤ adjusted D R r.1 c (zed D R r.2 c) + adjusted D R r.2 c (zed D R r.1 c)
  dsimp only at G
  have H := flag_nn (top D c r.1 false)
  have M : 38 ≤ adjusted D R r.1 c (zed D R r.2 c) := by
    rw [adjusted,W.entry,flag_off N]
    unfold vv; omega
  omega

lemma Arena.rescue (A : Arena D R c U ι) (h : Hf {c} U ι q) {j}
    (hj : j ∈ U \ {c}) (hm : ({c,j} : Finset α) ∉ D) (hn : joint D R c q < 0) :
    24 ≤ joint D R c (tf j (ι j) q) := by
  rcases A.deficit h hn with a|a
  · exact A.move h hj hm hn a
  rw [← joint_swap]
  exact A.move (h.swap A.inv) hj hm (by rw [← joint_swap] at hn;exact hn) a

lemma Arena.joint_low (A : Arena D R c U ι) (h : Hf {c} U ι q) : -24 ≤ joint D R c q := by
  exact add_le_add (A.low h _ (zed_lt _ _ q.2 _)) (A.low (h.swap A.inv) _ (zed_lt _ _ q.1 _))

lemma Arena.missing [Fintype α] (A : Arena D R c U ι) (N : ¬OMA.AllActive.radial D c U) :
    0 ≤ ∑ q ∈ space c U ι, joint D R c q := by
  unfold OMA.AllActive.radial at N
  push Not at N
  obtain ⟨j,hj,hc,hm⟩ := N
  have K : j ∈ U \ {c} := mem_sdiff.mpr ⟨hj,mt mem_singleton.mp hc⟩
  have E := permute_sum (A := space c U ι) _ (fun _ h => A.flip h K) (tf_tf j _) (joint D R c)
  have L : 0 ≤ ∑ q ∈ space c U ι, (joint D R c q + joint D R c (tf j (ι j) q)) := by
    refine sum_nonneg fun q hq => ?_
    have h := in_space.mp hq
    have g := h.flip A.inv K
    by_cases hn : joint D R c q < 0
    · have := A.joint_low h; have := A.rescue h K hm hn; omega
    by_cases hn' : joint D R c (tf j (ι j) q) < 0
    · have a := A.rescue g K hm hn'
      rw [tf_tf] at a
      have := A.joint_low g
      omega
    omega
  rw [sum_add_distrib,E] at L
  omega
end OMA.AllActive

namespace OMA.AllActive
open Finset

/-- Corrections with zero sum over incidences. The first three factors have mean zero
at each vertex. The fourth term sums to zero by the degree identity. -/
def coefA (r c : ℤ) := - (if r = 1 then (1:ℤ) else 0) - (if r+c = 5 then 1 else 0)
def coefB (c : ℤ) := - (if c = 1 then (1:ℤ) else 0) + (if c = 3 then 6 else 0)
def coefF (d r c : ℤ) := - (if c-r = 3 then (1:ℤ) else 0)
  - (if r = 1 then 3 else 0) - (if r+c = 4 then 1 else 0)
  - (if c = 4 then 7 else 0) - (if d = 1 then 2 else 0)
def correction (s d r c a b f : ℤ) :=
  coefA r c * (4*a-r) + coefB c * (4*b-c) + coefF d r c * (4*f-d) - 3*(5*d-2*s)

def localCheck (s f p q a b r c t u : ℕ) :=
  let d := (p : ℤ) + f
  let e := (q : ℤ) + f
  let R := (r : ℤ) + a
  let C := (c : ℤ) + b
  let T := (t : ℤ) + b
  let U := (u : ℤ) + a
  decide (10 - 3*(s : ℤ) + correction s d R C a b f + correction s e T U b a f ≤
    4 * price (1 + (s : ℤ) - d - e + f + r + t) (3 + f + (c : ℤ) + u) +
    price (s - d + R) (6 + C) + price (s - e + T) (6 + U))

def check_s (s : ℕ) :=
  (List.range 2).all fun f => (List.range 3).all fun p => (List.range 3).all fun q =>
    decide (s < f+p+q) || (List.range 2).all fun a => (List.range 2).all fun b =>
      (List.range 4).all fun r => (List.range 4).all fun c =>
        (List.range 4).all fun t => (List.range 4).all fun u => localCheck s f p q a b r c t u
set_option maxHeartbeats 60000000 in
theorem check_0 : check_s 0 = true := by decide +kernel
set_option maxHeartbeats 60000000 in
theorem check_1 : check_s 1 = true := by decide +kernel
set_option maxHeartbeats 60000000 in
theorem check_2 : check_s 2 = true := by decide +kernel

theorem checked_local (s f p q a b r c t u : ℕ) (hs : s < 3) (hf : f < 2)
    (hpq : f+p+q ≤ s) (ha : a < 2) (hb : b < 2) (hr : r < 4) (hc : c < 4)
    (ht : t < 4) (hu : u < 4) : localCheck s f p q a b r c t u = true := by
  have E : check_s s = true := by
    interval_cases s
    · exact check_0
    · exact check_1
    · exact check_2
  simp only [check_s,List.all_eq_true,List.mem_range,Bool.or_eq_true,decide_eq_true_eq] at E
  exact ((E f hf p (by omega) q (by omega)).resolve_left (not_lt.mpr hpq))
    a ha b hb r hr c hc t ht u hu

theorem certificate (s f d e a b r c t u : ℤ) (hs : s ≤ 2) (hf : 0 ≤ f ∧ f ≤ 1)
    (hp : f ≤ d) (hq : f ≤ e) (hpq : d+e-f ≤ s) (ha : 0 ≤ a ∧ a ≤ 1)
    (hb : 0 ≤ b ∧ b ≤ 1) (hr : a ≤ r ∧ r ≤ a+3) (hc : b ≤ c ∧ c ≤ b+3)
    (ht : b ≤ t ∧ t ≤ b+3) (hu : a ≤ u ∧ u ≤ a+3) :
    10 - 3*s + correction s d r c a b f + correction s e t u b a f ≤
    4 * price (1 + s - d - e + f + r + t - a - b) (3 + f + c + u - a - b) +
    price (s - d + r) (6 + c) + price (s - e + t) (6 + u) := by
  have E := checked_local s.toNat f.toNat (d-f).toNat (e-f).toNat a.toNat b.toNat
    (r-a).toNat (c-b).toNat (t-b).toNat (u-a).toNat
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  simp only [localCheck,decide_eq_true_eq] at E
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ s),Int.toNat_of_nonneg hf.1,
    Int.toNat_of_nonneg ha.1, Int.toNat_of_nonneg hb.1,
    Int.toNat_of_nonneg (sub_nonneg.mpr hp),Int.toNat_of_nonneg (sub_nonneg.mpr hq),
    Int.toNat_of_nonneg (sub_nonneg.mpr hr.1),Int.toNat_of_nonneg (sub_nonneg.mpr hc.1),
    Int.toNat_of_nonneg (sub_nonneg.mpr ht.1),Int.toNat_of_nonneg (sub_nonneg.mpr hu.1)] at E
  simp only [sub_add_cancel] at E
  rw [show 1+s-d-e+f+r+t-a-b = 1+s-d-e+f+(r-a)+(t-b) by ring,
      show 3+f+c+u-a-b = 3+f+(c-b)+(u-a) by ring]
  exact E

end OMA.AllActive

namespace OMA.AllActive
open Finset
variable {α : Type*} [DecidableEq α]

def link (D : Finset (Finset α)) (i j : α) : ℤ :=
  if ({i,j} : Finset α) ∈ D then 1 else 0
def degree (D : Finset (Finset α)) (i : α) (S : Finset α) := ∑ j ∈ S, link D i j
variable {D : Finset (Finset α)} {S : Finset α} {i j : α}

lemma link_bounds (D : Finset (Finset α)) (i j) : 0 ≤ link D i j ∧ link D i j ≤ 1 := by
  unfold link;split <;> decide
lemma link_symm (D : Finset (Finset α)) (i j) : link D i j = link D j i := by
  rw [link,link,pair_comm]
lemma degree_bounds (D : Finset (Finset α)) (i : α) (S : Finset α) :
    0 ≤ degree D i S ∧ degree D i S ≤ (S.card : ℤ) := by
  refine ⟨sum_nonneg fun j _ => (link_bounds _ _ _).1,?_⟩
  have E := sum_le_sum (s := S) fun j _ => (link_bounds D i j).2
  simpa [degree] using E

lemma degree_split (D : Finset (Finset α)) (i : α) (hj : j ∈ S) :
    degree D i S = link D i j + degree D i (S.erase j) :=
  (add_sum_erase S (link D i) hj).symm

lemma edge_insert (D : Finset (Finset α)) (hi : i ∉ S) :
    leafE D (insert i S) = leafE D S + degree D i S := by
  let A := D.filter (fun T => T ⊆ insert i S ∧ T.card = 2)
  have L : A.filter (fun T => i ∉ T) = D.filter (fun T => T ⊆ S ∧ T.card = 2) := by
    ext T
    simp only [A,mem_filter]
    constructor
    · rintro ⟨⟨d,k,c⟩,n⟩
      exact ⟨d,fun j hj => (mem_insert.mp (k hj)).resolve_left fun e => n (e ▸ hj),c⟩
    · rintro ⟨d,k,c⟩
      exact ⟨⟨d,k.trans (subset_insert _ _),c⟩,fun h => hi (k h)⟩
  have E : (S.filter (fun j => ({i,j} : Finset α) ∈ D)).card =
      (A.filter (fun T => i ∈ T)).card := by
    refine card_bij (fun j _ => ({i,j} : Finset α)) ?_ ?_ ?_
    · intro j hj
      obtain ⟨a,b⟩ := mem_filter.mp hj
      have n : i ≠ j := by rintro rfl;exact hi a
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨b,insert_subset_insert i (singleton_subset_iff.mpr a),
        by simp [n]⟩, mem_insert_self _ _⟩
    · intro j hj k hk e
      have m : j ∈ ({i,k} : Finset α) := e ▸ mem_insert_of_mem (mem_singleton_self j)
      exact mem_singleton.mp ((mem_insert.mp m).resolve_left fun n => hi (n ▸ (mem_filter.mp hj).1))
    · intro T ht
      obtain ⟨ha,hc⟩ := mem_filter.mp ht
      obtain ⟨hd,hq,hp⟩ := mem_filter.mp ha
      obtain ⟨j,hj,n,rfl⟩ := two_ext hp hc
      exact ⟨j,mem_filter.mpr ⟨(mem_insert.mp (hq hj)).resolve_left n,hd⟩,rfl⟩
  have K := card_filter_add_card_filter_not (s := A) (p := fun T => i ∈ T)
  rw [L,← E] at K
  have F : degree D i S = ((S.filter (fun j => ({i,j} : Finset α) ∈ D)).card : ℤ) := by
    simp [degree,link,sum_boole]
  rw [F,leafE,leafE,← K,Nat.cast_add,add_comm]

lemma edge_erase (D : Finset (Finset α)) (hi : i ∈ S) :
    leafE D S = leafE D (S.erase i) + degree D i (S.erase i) := by
  rw [← edge_insert D (notMem_erase i S),insert_erase hi]

lemma handshake (D : Finset (Finset α)) (S : Finset α) :
    (∑ i ∈ S, degree D i (S.erase i)) = 2 * leafE D S := by
  induction S using Finset.induction_on with
  | empty =>
    have E : D.filter (fun T => T ⊆ ∅ ∧ T.card = 2) = ∅ := by
      ext T; simp; rintro _ rfl; simp
    rw [leafE,E]; simp
  | @insert i S hi ih =>
    rw [sum_insert hi,erase_insert hi,edge_insert D hi]
    have K (j) (hj : j ∈ S) : degree D j ((insert i S).erase j) =
        link D i j + degree D j (S.erase j) := by
      have e : j ≠ i := by rintro rfl;exact hi hj
      rw [erase_insert_of_ne e.symm,degree,sum_insert (by simp [hi]),link_symm D j i]
      rfl
    rw [sum_congr rfl K,sum_add_distrib,ih]
    unfold degree
    ring

lemma graph_complete (h : S.card = 5) (d : leafE D S = 10) :
    ∀ T ⊆ S, leafE D T = ((T.card.choose 2) : ℤ) := by
  let B := D.filter (fun T => T ⊆ S ∧ T.card = 2)
  have e : B = S.powersetCard 2 := by
    apply eq_of_subset_of_card_le
    · intro T ht
      exact mem_powersetCard.mpr (mem_filter.mp ht).2
    rw [card_powersetCard,h]
    have dh : (B.card : ℤ) = 10 := d
    rw [show Nat.choose 5 2 = 10 by decide]
    omega
  intro T ht
  have E : D.filter (fun X => X ⊆ T ∧ X.card = 2) = T.powersetCard 2 := by
    ext X
    simp only [mem_filter,mem_powersetCard]
    refine ⟨And.right, fun a => ⟨?_,a⟩⟩
    have H : X ∈ B := e.symm ▸ mem_powersetCard.mpr ⟨a.1.trans ht,a.2⟩
    exact (mem_filter.mp H).1
  rw [leafE,E,card_powersetCard]

end OMA.AllActive

namespace OMA.AllActive
open Finset
variable {α : Type*} [DecidableEq α]
variable {D : Finset (Finset α)} {R U Q : Finset α} {c : α} {ι : α → α}
variable {q r s : Finset α × Finset α} {i j : α}

def switched (q r : Finset α × Finset α) := q.1 \ r.1
def turn (ι : α → α) (q : Finset α × Finset α) (i : α) := tf i (ι i) q
lemma Hf.outside (h : Hf {c} U ι q) (hi : i ∈ q.1.erase c) : ι i ∉ q.1 :=
  (h.2.2.2.2 i (h.leaves hi)).mp (mem_erase.mp hi).2
lemma Arena.mate (A : Arena D R c U ι) (h : Hf {c} U ι q) (hi : i ∈ q.1.erase c) :
    ι i ∈ q.2.erase c := by
  have K := (A.inv i (h.leaves hi)).1
  exact mem_erase.mpr ⟨mt mem_singleton.mpr (mem_sdiff.mp K).2,(h.not2 K).mpr (h.outside hi)⟩

lemma Arena.turnValid (A : Arena D R c U ι) (h : Hf {c} U ι q) (hi : i ∈ q.1.erase c) :
    Hf {c} U ι (turn ι q i) := h.flip A.inv (h.leaves hi)

lemma Hf.stays (h : Hf {c} U ι q) (hi : i ∈ q.1.erase c) (hj : j ∈ (q.1.erase c).erase i) :
    j ∈ (turn ι q i).1.erase c := by
  obtain ⟨a,b⟩ := mem_erase.mp hj
  rw [turn,h.flip_eq hi]
  exact mem_erase.mpr ⟨(mem_erase.mp b).1,mem_insert_of_mem
    (mem_erase.mpr ⟨a,(mem_erase.mp b).2⟩)⟩

lemma Arena.leftTurn (A : Arena D R c U ι) (h : Hf {c} U ι q) (hi : i ∈ q.1.erase c) :
    (OMA.AllActive.turn ι q i).1.erase c = insert (ι i) ((q.1.erase c).erase i) := by
  rw [OMA.AllActive.turn,h.flip_eq hi,erase_insert_of_ne (mem_erase.mp (A.mate h hi)).1,
    erase_right_comm]

lemma Arena.rightTurn (A : Arena D R c U ι) (h : Hf {c} U ι q) (hi : i ∈ q.1.erase c) :
    (OMA.AllActive.turn ι q i).2.erase c = insert i ((q.2.erase c).erase (ι i)) := by
  have K := A.leftTurn (h.swap A.inv) (A.mate h hi)
  unfold OMA.AllActive.turn tf fl at K
  rw [(A.inv i (h.leaves hi)).2] at K
  unfold OMA.AllActive.turn tf fl
  rw [Equiv.swap_comm]
  exact K

lemma Hf.switched_sub (_h : Hf {c} U ι q) (g : Hf {c} U ι r) :
    switched q r ⊆ q.1.erase c := by
  intro i hi
  obtain ⟨a,b⟩ := mem_sdiff.mp hi
  exact mem_erase.mpr ⟨fun e => b (e ▸ g.common.1),a⟩

lemma Arena.index_inj (_A : Arena D R c U ι) (h : Hf {c} U ι q) (g : Hf {c} U ι r)
    (k : Hf {c} U ι s) (e : switched q r = switched q s) : r = s := by
  have E (i) (hi : i ∈ q.1) : i ∈ r.1 ↔ i ∈ s.1 := by
    have L := Finset.ext_iff.mp e i
    simp [switched,hi] at L
    tauto
  apply g.fixed k
  ext i
  by_cases a : i ∈ q.1
  · exact E i a
  by_cases b : i ∈ U
  · have c' : i ∈ U \ {c} := mem_sdiff.mpr ⟨b,fun y => a (mem_singleton.mp y ▸ h.common.1)⟩
    have t : ι i ∈ q.1 := by by_contra v;exact a ((h.2.2.2.2 i c').mpr v)
    rw [g.2.2.2.2 i c',k.2.2.2.2 i c',E _ t]
  simp [show i ∉ r.1 from fun v => b (g.subset v),show i ∉ s.1 from fun v => b (k.subset v)]

lemma Hf.idx1 (h : Hf {c} U ι q) (hi : i ∈ q.1.erase c) :
    switched q (turn ι q i) = {i} := by
  rw [switched,turn,h.flip_eq hi]
  ext x
  simp only [mem_sdiff,mem_insert,mem_erase,mem_singleton]
  have H := h.outside hi
  have I := (mem_erase.mp hi).2
  by_cases a : x = i
  · subst x
    exact iff_of_true ⟨I,fun e => e.elim (fun t => H (t ▸ I)) (fun t => t.1 rfl)⟩ rfl
  tauto

lemma Arena.idx2 (A : Arena D R c U ι) (h : Hf {c} U ι q) (hi : i ∈ q.1.erase c)
    (hj : j ∈ (q.1.erase c).erase i) :
    switched q (OMA.AllActive.turn ι (OMA.AllActive.turn ι q i) j) = {i,j} := by
  have gi := A.turnValid h hi
  have gj := h.stays hi hj
  change q.1 \ (tf j (ι j) (OMA.AllActive.turn ι q i)).1 = _
  rw [gi.flip_eq gj,OMA.AllActive.turn,h.flip_eq hi]
  ext x
  have I := (mem_erase.mp hi).2
  have J := (mem_erase.mp (mem_erase.mp hj).2).2
  have K := h.outside hi
  have L := h.outside (mem_erase.mp hj).2
  simp only [mem_sdiff,mem_insert,mem_erase,mem_singleton]
  by_cases a : x = i
  · subst x
    simp [I,show i ≠ ι i from fun e => K (e ▸ I),show i ≠ ι j from fun e => L (e ▸ I)]
  by_cases b : x = j
  · subst x
    simp [J,show j ≠ ι j from fun e => L (e ▸ J)]
  tauto

lemma Hf.index_card (h : Hf {c} U ι q) (g : Hf {c} U ι r) :
    (switched q r).card + (switched q r.swap).card = 5 := by
  have E : switched q r ∪ switched q r.swap = q.1.erase c := by
    ext x
    change x ∈ (q.1 \ r.1) ∪ (q.1 \ r.2) ↔ _
    have G := Finset.ext_iff.mp g.2.2.1 x
    simp only [mem_inter,mem_singleton] at G
    simp only [mem_union,mem_sdiff,mem_erase]
    tauto
  have K : Disjoint (switched q r) (switched q r.swap) := by
    rw [disjoint_left]
    intro x hx hy
    have H := h.subset (mem_sdiff.mp hx).1
    rw [← g.2.2.2.1,mem_union] at H
    exact H.elim (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).2
  rw [← card_union_of_disjoint K,E,h.five]

end OMA.AllActive

namespace OMA.AllActive
open Finset
variable {α : Type*} [DecidableEq α]

def dbl (L : Finset α) (F : α → α → ℤ) := ∑ i ∈ L, ∑ j ∈ L.erase i, F i j

lemma dbl_comm (L : Finset α) (F : α → α → ℤ) :
    dbl L F = dbl L (fun i j => F j i) := by
  have K (F : α → α → ℤ) :
      dbl L F = ∑ i ∈ L, ∑ j ∈ L, if j ≠ i then F i j else 0 := by
    refine sum_congr rfl fun i _ => ?_
    have e : L.erase i = L.filter fun j => j ≠ i := by ext; simp [and_comm]
    rw [e,sum_filter]
  rw [K,K,sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by exact if_congr ne_comm rfl rfl

lemma dbl_add (L : Finset α) (F G : α → α → ℤ) :
    dbl L (fun i j => F i j + G i j) = dbl L F + dbl L G := by
  simp only [dbl,sum_add_distrib]

lemma dbl_left {L : Finset α} (e : L.card = 5) (F : α → ℤ) :
    dbl L (fun i _ => F i) = 4 * ∑ i ∈ L, F i := by
  rw [mul_sum]
  exact sum_congr rfl fun i hi => by
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem hi,e]
    norm_num

lemma dbl_pick {L S : Finset α} (hs : S ⊆ L) (v : ℤ) :
    dbl L (fun i j => if S = {i,j} then v else 0) = if S.card = 2 then 2*v else 0 := by
  by_cases a : S.card = 2
  · rw [if_pos a]
    obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp a
    have I : i ∈ L := hs (mem_insert_self _ _)
    have J : j ∈ L := hs (mem_insert_of_mem (mem_singleton_self j))
    have K (i j : α) (hij : i ≠ j) (I : i ∈ L) (J : j ∈ L) :
        ∑ k ∈ L.erase i, (if ({i,j} : Finset α) = {i,k} then v else 0) = v := by
      rw [sum_eq_single_of_mem j (mem_erase.mpr ⟨hij.symm,J⟩), if_pos rfl]
      intro k hk he
      apply if_neg
      intro hx
      have m : j ∈ ({i,k} : Finset α) := hx ▸ mem_insert_of_mem (mem_singleton_self _)
      exact he (mem_singleton.mp ((mem_insert.mp m).resolve_left hij.symm)).symm
    rw [dbl,← sum_subset hs]
    · rw [sum_pair hij,K i j hij I J]
      have T := K j i hij.symm J I
      rw [pair_comm j i] at T
      rw [T];ring
    · intro k hk he
      refine sum_eq_zero fun l _ => if_neg fun e => ?_
      exact he (e.symm ▸ mem_insert_self _ _)
  rw [if_neg a,dbl]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j hj => if_neg fun e => ?_
  exact a (by rw [e];simp [(mem_erase.mp hj).1.symm])

lemma single_pick {L S : Finset α} (hs : S ⊆ L) (v : ℤ) :
    (∑ i ∈ L, if S = {i} then v else 0) = if S.card = 1 then v else 0 := by
  by_cases a : S.card = 1
  · rw [if_pos a]
    obtain ⟨i,rfl⟩ := card_eq_one.mp a
    simp [singleton_subset_iff.mp hs]
  rw [if_neg a]
  exact sum_eq_zero fun i _ => if_neg fun e => a (by rw [e,card_singleton])

lemma dbl_sum {β : Type*} (L : Finset α) (Z : Finset β) (F : α → α → β → ℤ) :
    dbl L (fun i j => ∑ r ∈ Z, F i j r) = ∑ r ∈ Z, dbl L (fun i j => F i j r) := by
  unfold dbl
  rw [sum_comm (s := Z)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]

variable [Fintype α]
variable {D : Finset (Finset α)} {R U Q : Finset α} {c : α} {ι : α → α}
variable {q r s : Finset α × Finset α} {i j : α}

lemma Arena.pick (A : Arena D R c U ι) (h : Hf {c} U ι q) (g : Hf {c} U ι r)
    {T : Finset α} (e : switched q r = T) (F : Finset α × Finset α → ℤ) :
    (∑ v ∈ space c U ι, if switched q v = T then F v else 0) = F r := by
  rw [sum_eq_single_of_mem r (in_space.mpr g),if_pos e]
  exact fun v hv hne => if_neg fun hv' => hne
    (A.index_inj h (in_space.mp hv) g (hv'.trans e.symm))

lemma Arena.shell (A : Arena D R c U ι) (h : Hf {c} U ι q)
    (F : Finset α × Finset α → ℤ) (sym : ∀ r, F r.swap = F r) :
    (∑ r ∈ space c U ι, F r) =
    2*F q + 2*(∑ i ∈ q.1.erase c, F (turn ι q i)) +
      dbl (q.1.erase c) (fun i j => F (turn ι (turn ι q i) j)) := by
  let L := q.1.erase c
  let Z := space c U ι
  let K := fun (r : Finset α × Finset α) =>
    if (switched q r).card ≤ 2 then F r else 0
  have E : ∑ r ∈ Z, F r = 2 * ∑ r ∈ Z, K r := by
    rw [two_mul]
    have M := permute_sum (A := Z) Prod.swap (fun _ hv => A.swap hv) (fun _ => rfl) K
    calc
      _ = ∑ r ∈ Z, (K r.swap + K r) := by
        refine sum_congr rfl fun r hr => ?_
        have T := h.index_card (in_space.mp hr)
        unfold K
        rw [sym r]
        split_ifs <;> omega
      _ = _ := by rw [sum_add_distrib,M]
  have B : (∑ i ∈ L, F (turn ι q i)) =
      ∑ r ∈ Z, if (switched q r).card = 1 then F r else 0 := by
    have E (i) (hi : i ∈ L) := A.pick h (A.turnValid h hi) (h.idx1 hi) F
    rw [← sum_congr rfl E,sum_comm]
    exact sum_congr rfl fun r hr => single_pick (h.switched_sub (in_space.mp hr)) (F r)
  have C : dbl L (fun i j => F (turn ι (turn ι q i) j)) =
      ∑ r ∈ Z, if (switched q r).card = 2 then 2 * F r else 0 := by
    let V := fun i j (r : Finset α × Finset α) =>
      if switched q r = {i,j} then F r else 0
    refine Eq.trans ?_ ((dbl_sum L Z V).trans ?_)
    · refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
      exact (A.pick h (A.turnValid (A.turnValid h hi) (h.stays hi hj)) (A.idx2 h hi hj) F).symm
    · exact sum_congr rfl fun r hr => dbl_pick (h.switched_sub (in_space.mp hr)) (F r)
  have B0 := A.pick h h (show switched q q = ∅ by simp [switched]) F
  rw [E,B,C,← B0,mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun r hr => ?_
  unfold K
  simp only [← card_eq_zero]
  split_ifs <;> omega

end OMA.AllActive

namespace OMA.AllActive
open Finset
variable {α : Type*} [DecidableEq α]
variable {D : Finset (Finset α)} {R U S : Finset α} {c : α} {ι : α → α}
variable {q r s : Finset α × Finset α} {i j a b : α}

lemma degree_residual (D : Finset (Finset α)) (a : α) (hi : i ∈ S) (hj : j ∈ S.erase i)
    (hs : S.card = 5) : link D a j ≤ degree D a (S.erase i) ∧
    degree D a (S.erase i) ≤ link D a j + 3 := by
  have K := degree_bounds D a ((S.erase i).erase j)
  rw [card_erase_of_mem hj,card_erase_of_mem hi,hs] at K
  rw [degree_split D a hj]
  omega

lemma degree_remove (D : Finset (Finset α)) (hi : i ∈ S) (hj : j ∈ S.erase i) :
    leafE D ((S.erase i).erase j) = leafE D S - degree D i (S.erase i)
      - degree D j (S.erase j) + link D i j := by
  obtain ⟨ji,js⟩ := mem_erase.mp hj
  have k := degree_split D j (mem_erase.mpr ⟨ji.symm,hi⟩ : i ∈ S.erase j)
  rw [erase_right_comm,link_symm D j i] at k
  rw [edge_erase D hi,edge_erase D hj]
  omega

lemma degree_enter (D : Finset (Finset α)) (hi : i ∈ S) (hj : j ∈ S.erase i)
    (ha : a ∉ S) (hb : b ∉ S) (hne : a ≠ b) :
    leafE D (insert b ((insert a (S.erase i)).erase j)) =
      leafE D ((S.erase i).erase j) + link D a b +
      degree D a (S.erase i) + degree D b (S.erase j) - link D a j - link D b i := by
  obtain ⟨ji,js⟩ := mem_erase.mp hj
  have aj : a ≠ j := by rintro rfl;exact ha js
  have ka := degree_split D a hj
  have kb := degree_split D b (mem_erase.mpr ⟨ji.symm,hi⟩ : i ∈ S.erase j)
  rw [erase_right_comm] at kb
  have N : a ∉ (S.erase i).erase j := by simp [ha]
  rw [erase_insert_of_ne aj,edge_insert D (by simp [hne.symm,hb]),edge_insert D N,
    degree_split D b (mem_insert_self _ _),erase_insert N,link_symm D b a]
  omega

lemma five_complete (h : S.card = 5) (d : leafE D S = 10) (hi : i ∈ S) :
    leafE D (S.erase i) = 6 := by
  rw [graph_complete h d _ (erase_subset _ _),card_erase_of_mem hi,h]
  decide

lemma five_triple (h : S.card = 5) (d : leafE D S = 10) (hi : i ∈ S) (hj : j ∈ S.erase i) :
    leafE D ((S.erase i).erase j) = 3 ∧ link D i j = 1 := by
  obtain ⟨ji,js⟩ := mem_erase.mp hj
  have x := five_complete h d hi
  have y := five_complete h d js
  have z : leafE D ((S.erase i).erase j) = 3 := by
    rw [graph_complete h d _ ((erase_subset _ _).trans (erase_subset _ _)),
      card_erase_of_mem hj,card_erase_of_mem hi,h]
    decide
  have k := degree_remove D hi hj
  have l := edge_erase D hi
  have m := edge_erase D js
  exact ⟨z,by omega⟩

def val (D : Finset (Finset α)) (c : α) (q : Finset α × Finset α) :=
  price (leafE D (q.1.erase c)) (leafE D (q.2.erase c))

lemma val_swap (D : Finset (Finset α)) (c : α) (q : Finset α × Finset α) :
    val D c q.swap = val D c q := by
  simp only [val,Prod.fst_swap,Prod.snd_swap,price]
  omega

lemma Arena.outer (_A : Arena D R c U ι) (h : Hf {c} U ι q) (hi : i ∈ q.1.erase c) :
    i ∉ q.2.erase c ∧ ι i ∉ q.1.erase c := by
  rw [mem_erase,mem_erase]
  exact ⟨fun a => (h.not2 (h.leaves hi)).mp a.2 (mem_erase.mp hi).2,fun a => h.outside hi a.2⟩

lemma Arena.dual (A : Arena D R c U ι) (h : Hf {c} U ι q) (hi : i ∈ q.1.erase c)
    (hj : j ∈ (q.1.erase c).erase i) : ι j ∈ (q.2.erase c).erase (ι i) := by
  obtain ⟨e,a⟩ := mem_erase.mp hj
  exact mem_erase.mpr ⟨fun k => e (by
    rw [← (A.inv _ (h.leaves a)).2,k,(A.inv _ (h.leaves hi)).2]), A.mate h a⟩

lemma Arena.one_value (A : Arena D R c U ι) (h : Hf {c} U ι q) (hi : i ∈ q.1.erase c)
    (d : leafE D (q.2.erase c) = 10) :
    val D c (turn ι q i) =
      price (leafE D (q.1.erase c) - degree D i ((q.1.erase c).erase i)
        + degree D (ι i) ((q.1.erase c).erase i))
        (6 + degree D i ((q.2.erase c).erase (ι i))) := by
  obtain ⟨x,y⟩ := A.outer h hi
  rw [val,A.leftTurn h hi,A.rightTurn h hi,
    edge_insert D (show ι i ∉ (q.1.erase c).erase i from fun k => y (mem_erase.mp k).2),
    edge_insert D (show i ∉ (q.2.erase c).erase (ι i) from fun k => x (mem_erase.mp k).2),
    five_complete (h.swap A.inv).five d (A.mate h hi),edge_erase D hi]
  ring_nf

lemma Arena.two_value (A : Arena D R c U ι) (h : Hf {c} U ι q) (hi : i ∈ q.1.erase c)
    (hj : j ∈ (q.1.erase c).erase i) (d : leafE D (q.2.erase c) = 10) :
    val D c (turn ι (turn ι q i) j) =
      price (1 + leafE D (q.1.erase c) - degree D i ((q.1.erase c).erase i)
        - degree D j ((q.1.erase c).erase j) + link D i j +
        degree D (ι i) ((q.1.erase c).erase i) + degree D (ι j) ((q.1.erase c).erase j)
        - link D (ι i) j - link D (ι j) i)
        (3 + link D i j + degree D i ((q.2.erase c).erase (ι i)) +
        degree D j ((q.2.erase c).erase (ι j)) - link D (ι i) j - link D (ι j) i) := by
  have H := h.stays hi hj
  have K := A.turnValid h hi
  have I := A.mate h hi
  have J := A.dual h hi hj
  obtain ⟨x,y⟩ := A.outer h hi
  obtain ⟨k,l⟩ := A.outer h (mem_erase.mp hj).2
  obtain ⟨t,z⟩ := five_triple (h.swap A.inv).five d I J
  rw [val,A.leftTurn K H,A.rightTurn K H,A.leftTurn h hi,A.rightTurn h hi,
    degree_enter D hi hj y l (mem_erase.mp J).1.symm,
    degree_enter D I J x k (mem_erase.mp hj).1.symm,degree_remove D hi hj,z,t,
    link_symm D i (ι j),link_symm D j (ι i)]
  ring_nf
end OMA.AllActive

namespace OMA.AllActive
open Finset
variable {α : Type*} [DecidableEq α]
variable {D : Finset (Finset α)} {R U S : Finset α} {c : α} {ι : α → α}
variable {q r s : Finset α × Finset α} {i j : α}

lemma Arena.column (A : Arena D R c U ι) (h : Hf {c} U ι q) (hi : i ∈ q.1.erase c) :
    (∑ j ∈ (q.1.erase c).erase i, link D (ι j) i) =
      degree D i ((q.2.erase c).erase (ι i)) := by
  refine sum_bij (fun j _ => ι j) (fun _ hj => A.dual h hi hj) ?_ ?_ ?_
  · intro j hj k hk e
    rw [← (A.inv _ (h.leaves (mem_erase.mp hj).2)).2,e,(A.inv _ (h.leaves (mem_erase.mp hk).2)).2]
  · intro k hk
    have I := A.mate h hi
    have E := A.dual (h.swap A.inv) I hk
    rw [(A.inv _ (h.leaves hi)).2] at E
    exact ⟨ι k,E,(A.inv _ ((h.swap A.inv).leaves (mem_erase.mp hk).2)).2⟩
  · exact fun _ _ => link_symm _ _ _

def tax (D : Finset (Finset α)) (c : α) (ι : α → α) (q : Finset α × Finset α)
    (i j : α) :=
  correction (leafE D (q.1.erase c)) (degree D i ((q.1.erase c).erase i))
    (degree D (ι i) ((q.1.erase c).erase i)) (degree D i ((q.2.erase c).erase (ι i)))
    (link D (ι i) j) (link D (ι j) i) (link D i j)

lemma Arena.tax_zero (A : Arena D R c U ι) (h : Hf {c} U ι q) :
    dbl (q.1.erase c) (tax D c ι q) = 0 := by
  let L := q.1.erase c
  have E (i) (hi : i ∈ L) :
      ∑ j ∈ L.erase i, tax D c ι q i j =
        -12 * (5 * degree D i (L.erase i) - 2 * leafE D L) := by
    have K := A.column h hi
    have t : (L.erase i).card = 4 := by rw [card_erase_of_mem hi,h.five]
    have k1 : (∑ j ∈ L.erase i, link D i j) = degree D i (L.erase i) := rfl
    have k2 : (∑ j ∈ L.erase i, link D (ι i) j) = degree D (ι i) (L.erase i) := rfl
    simp only [tax,correction,← show L = q.1.erase c from rfl,sum_add_distrib,sum_sub_distrib,
      ← mul_sum,sum_const,nsmul_eq_mul,t,k1,k2]
    change (∑ j ∈ L.erase i, link D (ι j) i) = _ at K
    rw [K]
    norm_num
    ring
  rw [dbl,sum_congr rfl E,← mul_sum,sum_sub_distrib,← mul_sum,handshake,
    sum_const,nsmul_eq_mul,h.five]
  norm_num

lemma Arena.pair_cost (A : Arena D R c U ι) (h : Hf {c} U ι q) (hi : i ∈ q.1.erase c)
    (hj : j ∈ (q.1.erase c).erase i) (s : leafE D (q.1.erase c) ≤ 2)
    (d : leafE D (q.2.erase c) = 10) :
    10 - 3 * leafE D (q.1.erase c) + tax D c ι q i j + tax D c ι q j i ≤
      4 * val D c (turn ι (turn ι q i) j) + val D c (turn ι q i) + val D c (turn ι q j) := by
  obtain ⟨ji,js⟩ := mem_erase.mp hj
  have ij := (mem_erase.mpr ⟨ji.symm,hi⟩ : i ∈ (q.1.erase c).erase j)
  have I := A.mate h hi
  have J := A.mate h js
  have K := A.dual h hi hj
  have M := A.dual h js ij
  have p := (degree_residual D i hi hj h.five).1
  have r := (degree_residual D j js ij h.five).1
  have xy := degree_residual D i I K (h.swap A.inv).five
  have yx := degree_residual D j J M (h.swap A.inv).five
  rw [link_symm D j i] at r
  rw [link_symm D i (ι j)] at xy
  rw [link_symm D j (ι i)] at yx
  have t := degree_remove D hi hj
  have u := graph_nn D (((q.1.erase c).erase i).erase j)
  rw [A.two_value h hi hj d,A.one_value h hi d,A.one_value h js d,tax,tax,link_symm D j i]
  exact certificate _ _ _ _ _ _ _ _ _ _ s (link_bounds _ _ _) p r (by omega)
    (link_bounds _ _ _) (link_bounds _ _ _) (degree_residual D (ι i) hi hj h.five)
    xy (degree_residual D (ι j) js ij h.five) yx

end OMA.AllActive

namespace OMA.AllActive
open Finset
variable {α : Type*} [DecidableEq α]

lemma carousel {S : Finset α} (hs : S.card = 5) {C T : α → α → ℤ}
    (ct : dbl S C = 0) {W : α → ℤ} {s : ℤ}
    (p : ∀ i ∈ S, ∀ j ∈ S.erase i, 10 - 3*s + C i j + C j i ≤ 4*T i j + W i + W j) :
    20 * (10 - 3*s) ≤ 4 * dbl S T + 8 * ∑ i ∈ S, W i := by
  have E : dbl S (fun i j => 10 - 3*s + C i j + C j i) ≤
      dbl S (fun i j => 4*T i j + W i + W j) :=
    sum_le_sum fun i hi => sum_le_sum fun j hj => p i hi j hj
  have K : dbl S (fun i j => 4*T i j) = 4*dbl S T := by simp only [dbl,mul_sum]
  have L := (dbl_comm S C).symm.trans ct
  have M := dbl_comm S (fun i _ => W i)
  have N : dbl S (fun _ _ => 10 - 3*s) = 20 * (10 - 3*s) := by
    rw [dbl_left hs (fun _ => 10 - 3*s),sum_const,nsmul_eq_mul,hs]
    norm_num
    ring
  rw [dbl_add,dbl_add,ct,L,N,dbl_add,dbl_add,K,← M,dbl_left hs W] at E
  omega

lemma price_bad {e f : ℤ} (he : 0 ≤ e) (hf : 0 ≤ f) (h : price e f < 0) :
    (e ≤ 2 ∧ f = 10) ∨ (f ≤ 2 ∧ e = 10) := by
  have := due_b e
  have := due_b f
  unfold price lev at h
  split_ifs at h <;> omega
lemma price_floor {e : ℤ} (h : e ≤ 2) : 8*e - 24 ≤ price e 10 := by
  have := due_b e
  have := due_b 10
  have := lev_b e
  have := lev_b 10
  unfold price
  omega

variable [Fintype α]
variable {D : Finset (Finset α)} {R U Q : Finset α} {c : α} {ι : α → α}
variable {q : Finset α × Finset α}

lemma Arena.pivot (A : Arena D R c U ι) (h : Hf {c} U ι q)
    (s : leafE D (q.1.erase c) ≤ 2) (d : leafE D (q.2.erase c) = 10) :
    0 ≤ ∑ r ∈ space c U ι, val D c r := by
  have K := carousel h.five (A.tax_zero h) (s := leafE D (q.1.erase c))
    (W := fun i => val D c (turn ι q i))
    (T := fun i j => val D c (turn ι (turn ι q i) j))
    (fun _ hi _ hj => A.pair_cost h hi hj s d)
  have L : 8 * leafE D (q.1.erase c) - 24 ≤ val D c q := by
    rw [val,d]
    exact price_floor s
  rw [A.shell h _ (val_swap D c)]
  have := graph_nn D (q.1.erase c)
  omega

lemma Arena.graph (A : Arena D R c U ι) : 0 ≤ ∑ r ∈ space c U ι, val D c r := by
  by_cases P : ∀ r ∈ space c U ι, 0 ≤ val D c r
  · exact sum_nonneg P
  push Not at P
  obtain ⟨q,hq,hn⟩ := P
  have h := in_space.mp hq
  rcases price_bad (graph_nn D (q.1.erase c)) (graph_nn D (q.2.erase c)) hn with ⟨s,d⟩|⟨s,d⟩
  · exact A.pivot h s d
  exact A.pivot (h.swap A.inv) s d

end OMA.AllActive

namespace OMA.AllActive
open Finset
variable {α : Type*} [DecidableEq α]
variable {D : Finset (Finset α)} {R U Q : Finset α} {c : α} {ι : α → α}
variable {q r s : Finset α × Finset α}

lemma Arena.raw_eq (A : Arena D R c U ι) (h : Hf {c} U ι q) :
    vv (GG D R q) = entry D R q.1 c (zed D R q.2 c) := by
  let L := q.1.filter (· ∈ R)
  have hc : c ∈ L := mem_filter.mpr ⟨h.common.1,A.fam.sing (A.live _ (h.subset h.common.1))⟩
  have K : (∑ k ∈ L, (2 * ee D q.1 k - uu D R q.2 k * ee D q.1 k)) =
      (zed D R q.2 c : ℤ) * ee D q.1 c := by
    rw [sum_eq_single_of_mem c hc]
    · unfold zed uu
      split <;> simp; ring
    · intro k hk hn
      have N : k ∉ q.2 := by
        intro e
        have m : k ∈ q.1 ∩ q.2 := mem_inter.mpr ⟨(mem_filter.mp hk).1,e⟩
        rw [h.2.2.1,mem_singleton] at m
        exact hn m
      rw [uu_out N,sub_self]
  rw [sum_sub_distrib,← mul_sum] at K
  change 2 * xs D R q.1 - GG D R q = _ at K
  rw [entry]
  congr 1
  omega

variable [Fintype α]

lemma Arena.result (A : Arena D R c U ι) :
    0 ≤ ∑ q ∈ space c U ι, vv (GG D R q) := by
  have E := sum_congr (rfl : space c U ι = _) fun q hq => A.raw_eq (in_space.mp hq)
  rw [E]
  by_cases B : OMA.AllActive.radial D c U
  · have K : 0 ≤ ∑ q ∈ space c U ι, (paid D R q.1 c (zed D R q.2 c) +
        paid D R q.2 c (zed D R q.1 c)) :=
      A.graph.trans (sum_le_sum fun q hq => A.paid_pair (in_space.mp hq) B)
    let f := fun q : Finset α × Finset α => paid D R q.1 c (zed D R q.2 c)
    have S := permute_sum (A := space c U ι) Prod.swap (fun _ hv => A.swap hv) (fun _ => rfl) f
    rw [sum_add_distrib] at K
    change 0 ≤ (∑ q ∈ space c U ι, f q) + ∑ q ∈ space c U ι, f q.swap at K
    rw [S] at K
    have H := A.flow true
    have J := A.dividend
    rw [← mul_sum] at J
    simp only [f,paid,sum_add_distrib,sum_sub_distrib,← mul_sum] at K
    omega
  · have K := A.missing B
    let f := fun q : Finset α × Finset α => adjusted D R q.1 c (zed D R q.2 c)
    have S := permute_sum (A := space c U ι) Prod.swap (fun _ hv => A.swap hv) (fun _ => rfl) f
    unfold joint at K
    rw [sum_add_distrib] at K
    change 0 ≤ (∑ q ∈ space c U ι, f q) + ∑ q ∈ space c U ι, f q.swap at K
    rw [S] at K
    have H := A.flow false
    simp only [f,adjusted,sum_add_distrib,sum_sub_distrib,← mul_sum] at K
    omega

end OMA.AllActive

open Finset OMA.AllActive

set_option maxHeartbeats 1000000 in
/-- The matching-cube inequality for five active pairs and a common point.
The initial restrictions involving the signs of the scores are unnecessary. -/
theorem OMA.solution : OMA.R_mo_514705_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro n D R e u g ι h0 hD _ hat hrep huni he hu hg N M _ _ hI hl _ _ _ _ hNs _ hι
  have F : Fam D R := ⟨h0,hD,hat,hrep,huni⟩
  obtain rfl : e = ee D := funext fun Q => funext (he Q)
  obtain rfl : u = uu D R := funext fun Q => funext (hu Q)
  obtain ⟨c,E⟩ := card_eq_one.mp hI
  have G : Arena D R c (N ∪ M) ι := by
    refine ⟨F,?_,?_⟩
    · intro i hi
      exact (mem_union.mp hi).elim (hNs i) (hl i)
    · intro i hi
      rw [← E] at hi ⊢
      exact ⟨(hι i hi).1,(hι i hi).2.1⟩
  have hgg (q : Finset (Fin n) × Finset (Fin n)) :
      max (min (g q.1 q.2) 12) (g q.1 q.2 - 12) = vv (GG D R q) := by
    rw [hg q.1 q.2]
    rfl
  simp only [E,hgg]
  refine G.result.trans (le_of_eq (sum_congr ?_ (fun _ _ => rfl)))
  ext q
  simp only [space,mem_filter]
