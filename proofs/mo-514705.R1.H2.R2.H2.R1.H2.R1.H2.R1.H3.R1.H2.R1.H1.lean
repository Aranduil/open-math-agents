import OMAReductions.R_mo_514705_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Step mo-514705.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1
-- Credit: @Aranduil

/-!
# Four active pairs and two common points

A window consists of the common points c,a and one endpoint of each
matched pair. Only c and a can be discounted by the opposite window.
Give each leaf i a colour 0,1,2,3 according as neither, the first, the
second or both of the pairs through i and c,a belong to the family.
An integer in base nine records the counts of colours 1,2,0 in order.

The local cost bounds below use intersection-closed traces on the six
labels. The exhaustive tests all use kernel reduction. The search,
negative-trace classification and flip operations are reused with credit
below. No assumption about the sign at the initial orientation is needed.

* When every triple {c,a,i} belongs, and neither common point is a hub,
  use the lower bound in Grid (Place.pair) and average it over the
  sixteen orientations. The four unordered colour pairs each have ten
  possibilities. The kernel checks all 10000 cases and Arena.scale
  proves that the computation gives the required average.
* When c is a hub, deficits require at least two leaves of colour 1,
  all on one side. Moving any one of these leaves gives a surplus of
  at least four. A surplus can be used at most once unless there are
  exactly two such leaves. In that case two payments of two suffice.
* When a triple is missing, first transfer twenty units from a sparse
  neighbour to each exposed window (Arena.flow). Pair up the terms by
  flipping the match of the missing leaf. A residual deficit is at most
  fifteen. It forces two opposing stars at the two windows containing
  the mate. There is then a matched pair of colours 1 and 2, usable
  for every such deficit. Flipping that fixed pair gives at least
  sixteen, by the mixed-colour bound in both windows (Arena.gain).
-/

namespace OMA.TwoActive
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
end OMA.TwoActive

-- Encoding, search and sparse-window exchange adapted from
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/419101
-- Credit: @Aranduil
namespace OMA.TwoActive
open Finset

def total (b : ℕ → Bool) : ℤ :=
  ∑ t ∈ range 64, if b t then (6 - 2 * (pc t : ℤ)) else 0

def external (b : ℕ → Bool) : Prop :=
  b 63 = true ∧ ∃ j < 6, 2 ≤ j ∧ ∀ t < 64, b t = true → bt t j = false → pc t ≤ 2

def free (b : ℕ → Bool) : Bool :=
  b 63 && (List.range 6).any (fun j => decide (2 ≤ j) && (List.range 64).all
    (fun t => decide (b t = true → bt t j = false → pc t ≤ 2)))

lemma free_spec (b) : free b = true ↔ external b := by
  simp only [free, external, Bool.and_eq_true, List.any_eq_true, List.mem_range,
    List.all_eq_true, decide_eq_true_eq]

lemma mono_vv {a b : ℤ} (h : a ≤ b) : vv a ≤ vv b := by unfold vv; omega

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

def zone (x c d : ℤ) := if x < 0 then
    (if c < 0 then (1:ℕ) else 0) + (if d < 0 then 2 else 0) else 0
def amount (x c d : ℤ) (z : ℕ) :=
  2 * x - (if z = 1 ∨ z = 3 then c else 0) - (if 2 ≤ z then d else 0)
def raw (b : ℕ → Bool) := amount (total b) (EE b 0) (EE b 1)
def cost (z t : ℕ) := amount (6 - 2 * (pc t : ℤ))
  (if bt t 0 then -1 else 1) (if bt t 1 then -1 else 1) z
def fRaw (b : ℕ → Bool) := amount (fTotal b) (fEE b 0) (fEE b 1)
def mirror (z : ℕ) : ℕ := if z = 1 then 2 else if z = 2 then 1 else z
lemma zone_le (x c d) : zone x c d < 4 := by unfold zone;split_ifs <;> decide
lemma zone_flip (x c d) : zone x d c = mirror (zone x c d) := by
  unfold zone;split_ifs <;> decide
lemma amount_flip (x c d z) (hz : z < 4) :
    amount x d c (mirror z) = amount x c d z := by
  interval_cases z <;> norm_num [amount,mirror] <;> ring
def paint (x y : Bool) : ℕ := (if x then 1 else 0) + (if y then 2 else 0)
def typ (b : ℕ → Bool) (i : ℕ) := paint (b (1 + 2^i)) (b (2 + 2^i))
def tag (k : ℕ) := if k = 1 then 1 else if k = 2 then 9 else if k = 0 then 81 else 0
def code4 (i j k l : ℕ) := tag i + tag j + tag k + tag l
def mark (b : ℕ → Bool) := code4 (typ b 2) (typ b 3) (typ b 4) (typ b 5)
def P (n : ℕ) := n % 9
def Qn (n : ℕ) := n / 9 % 9
def Rn (n : ℕ) := n / 81
structure Mask (b a : ℕ → Bool) : Prop where
  x : total b = total a
  u : EE b 0 = EE a 0
  v : EE b 1 = EE a 1
  all : ∀ s < 64, b s = a s
  m : mark b = mark a

lemma mask {b a : ℕ → Bool} (E : ∀ s < 64, b s = a s) : Mask b a := by
  refine ⟨?_,?_,?_,E,?_⟩
  · unfold total
    exact sum_congr rfl fun s hs => by rw [E s (mem_range.mp hs)]
  · unfold EE
    exact sum_congr rfl fun s hs => by rw [E s (mem_range.mp hs)]
  · unfold EE
    exact sum_congr rfl fun s hs => by rw [E s (mem_range.mp hs)]
  · have H (j) (hj : j < 6) : typ b j = typ a j := by
      unfold typ
      rw [E (1+2^j) (by interval_cases j <;> decide),E (2+2^j) (by interval_cases j <;> decide)]
    rw [mark,mark,H 2 (by decide),H 3 (by decide),H 4 (by decide),H 5 (by decide)]
lemma Mask.raw_eq {b a} (H : Mask b a) (z) : fRaw a z = raw b z := by
  simp [fRaw,raw,H.x,H.u,H.v]

lemma raw_sum (b z) :
    (∑ t ∈ range 64, if b t then cost z t else 0) = raw b z := by
  have E (p : Prop) [Decidable p] (f : ℕ → ℤ) :
      (if p then ∑ t ∈ range 64, f t else 0) = ∑ t ∈ range 64, if p then f t else 0 := by
    by_cases h : p <;> simp [h]
  rw [raw,amount,total,EE,EE,mul_sum,E,E,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  cases b t <;> simp [cost,amount]

end OMA.TwoActive

namespace OMA.TwoActive
open Finset

def init9 (t : ℕ) := Nat.ble (pc t) 1
def baseB (t : ℕ) := init9 t || Nat.beq t 3
def small9 (t : ℕ) := Nat.ble (pc t) 3
def both (t : ℕ) := bt t 0 && bt t 1
def triple (t : ℕ) := both t && Nat.beq (pc t) 3
def firstE (t : ℕ) := bt t 0 && Nat.beq (pc t) 2
def secondE (t : ℕ) := bt t 1 && Nat.beq (pc t) 2
def unshared (t : ℕ) := !(both t && bt t 2)
def firstS (t : ℕ) := baseB t || ((triple t || firstE t) && !bt t 2)
def secondS (t : ℕ) := baseB t || ((triple t || secondE t) && !bt t 2)
def twinS (t : ℕ) := baseB t || (triple t && !bt t 2)
def limitB (t : ℕ) := unshared t && (bt t 0 || small9 t)
def limitD (t : ℕ) := unshared t && (bt t 1 || small9 t)
def limitT (t : ℕ) := unshared t && (both t || small9 t)

def tinyFloor (z : ℕ) := if z = 0 then 60 else if z = 3 then 42 else 45
def sepFloor (z : ℕ) := if z = 3 then 4 else 12
def starFloor (z : ℕ) := if z = 0 then 36 else if z = 1 then 50 else if z = 2 then 24 else 42
def twinFloor (z : ℕ) := if z = 3 then 44 else 40
def slice9 (j : ℕ) (y : Bool) (t : ℕ) : ℤ :=
  if bt t j = y then 5 - 2 * (pc t : ℤ) + (if y then 2 else 0) else 0
def bound9 (A B : ℕ → Bool) (f : ℕ → ℤ) (p q : ℕ) :=
  run (fun t => (f t).toNat) (fun t => (-f t).toNat) (fun _ => false)
    A (fun t => B t && !A t) p q

set_option maxHeartbeats 60000000 in
theorem checkTiny : ∀ z < 4, bound9 init9 small9 (cost z) 0 (tinyFloor z) = true := by decide +kernel
set_option maxHeartbeats 60000000 in
theorem checkSep : ∀ z < 4, bound9 baseB unshared (cost z) 0 (sepFloor z) = true := by decide +kernel
set_option maxHeartbeats 60000000 in
theorem checkFirst : ∀ z < 4, bound9 firstS limitB (cost z) 0 (starFloor z) = true := by decide +kernel
set_option maxHeartbeats 60000000 in
theorem checkSecond : ∀ z < 4, bound9 secondS limitD (cost z) 0 (starFloor (mirror z)) = true := by decide +kernel
set_option maxHeartbeats 60000000 in
theorem checkTwin : ∀ z < 4, bound9 twinS limitT (cost z) 0 (twinFloor z) = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem checkLow : ∀ j < 2, bound9 init9 (fun t => !bt t j) (slice9 j false) 0 0 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
theorem checkHigh : ∀ j < 2, bound9 init9 (fun t => bt t j) (slice9 j true) 11 0 = true := by decide +kernel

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

lemma Ready.init {b} (H : Ready b) (t) (ht : t < 64) (h : init9 t = true) : b t = true :=
  H.sing t ht (ble_iff.mp h)
lemma Ready.base {b} (H : Ready b) (j) (hj : j < 2) : -11 ≤ total b - EE b j := by
  have L := estimate H (checkLow j hj) H.init fun t _ _ => by
    cases e : bt t j <;> simp [slice9,e]
  have U := estimate H (checkHigh j hj) H.init fun t _ _ => by
    cases e : bt t j <;> simp [slice9,e]
  have T : (∑ t ∈ range 64, if b t then slice9 j false t else 0) +
      (∑ t ∈ range 64, if b t then slice9 j true t else 0) = total b - EE b j := by
    rw [total,EE,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    cases e : bt t j <;> cases b t <;> simp [slice9,e] <;> ring
  omega

end OMA.TwoActive

namespace OMA.TwoActive
open Finset

def shape (b : ℕ → Bool) (z : ℕ) : Prop :=
  b 63 = true ∧ b 3 = true ∧
  (∀ t < 64, triple t = true → b t = true) ∧
  (∀ j < 6, 2 ≤ j → ∃ t < 64, b t = true ∧ bt t j = false ∧ 4 ≤ pc t) ∧
  (∀ t < 64, b t = true → 3 ≤ pc t →
    (z ≠ 2 → bt t 0 = true) ∧ (z ≠ 1 → bt t 1 = true))
def fShape (b : ℕ → Bool) (z : ℕ) :=
  b 63 && (b 3 &&
  ((List.range 64).all (fun t => decide (triple t = true → b t = true)) &&
  ((List.range 6).all (fun j => !decide (2 ≤ j) || (List.range 64).any
    (fun t => decide (b t = true ∧ bt t j = false ∧ 4 ≤ pc t))) &&
  (List.range 64).all (fun t => decide (b t = true → 3 ≤ pc t →
    (z ≠ 2 → bt t 0 = true) ∧ (z ≠ 1 → bt t 1 = true))))))
lemma fShape_spec (b z) : fShape b z = true ↔ shape b z := by
  simp only [fShape,shape,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    List.mem_range,decide_eq_true_eq,Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
    imp_iff_not_or]

def limited (m z : ℕ) : Prop :=
  (z = 1 ∧ Qn m = 0 ∧ Rn m = 0 ∧ 2 ≤ P m) ∨
  (z = 2 ∧ P m = 0 ∧ Rn m = 0 ∧ 2 ≤ Qn m) ∨
  (z = 3 ∧ Rn m = 4)
instance (m z) : Decidable (limited m z) := by unfold limited;infer_instance
def starPay (m z k : ℕ) : ℤ :=
  if z = 3 then (if k = 0 then -4 else if k = 3 then 4 else 7)
  else if k = z then 12 else if k = 3 then 0
  else 4 - (if k = 0 then 4 else 5) * ((P m + Qn m : ℕ) : ℤ)

def negTest (M : ℕ) :=
  let b := bt M
  let z := zone (fTotal b) (fEE b 0) (fEE b 1)
  (free b && decide (z ≤ 2 ∧ (b 3 = true → z = 0)) &&
    (List.range 4).all (fun k => decide (0 ≤ vv (fRaw b k) + 20 ∧
      (k = 0 → z ≠ 0 → 16 ≤ vv (fRaw b k) + 20)))) ||
    (fShape b z && decide (limited (mark b) z) &&
      (List.range 4).all (fun k => decide (starPay (mark b) z k ≤ vv (fRaw b k))))
set_option maxHeartbeats 60000000 in
theorem testNeg : tab.all negTest = true := by decide +kernel

end OMA.TwoActive

namespace OMA.TwoActive
open Finset

def hot (b : ℕ → Bool) := zone (total b) (EE b 0) (EE b 1)
lemma Mask.expose {b a} (E : Mask b a) (h : external a) : external b := by
  obtain ⟨f,j,hj,h1,k⟩ := h
  exact ⟨(E.all 63 (by decide)).trans f,j,hj,h1, fun t ht he =>
    k t ht ((E.all t ht).symm.trans he)⟩
lemma Mask.central {b a} (E : Mask b a) {z} (h : shape a z) : shape b z := by
  obtain ⟨f,k,t,v,l⟩ := h
  refine ⟨(E.all 63 (by decide)).trans f,(E.all 3 (by decide)).trans k,?_,?_,?_⟩
  · exact fun i hi e => (E.all i hi).trans (t i hi e)
  · intro j hj h2
    obtain ⟨i,hi,e,p⟩ := v j hj h2
    exact ⟨i,hi,(E.all i hi).trans e,p⟩
  exact fun i hi e => l i hi ((E.all i hi).symm.trans e)

lemma Ready.class {b} (H : Ready b) (hx : total b < 0) :
    (external b ∧ (hot b ≤ 2 ∧ (b 3 = true → hot b = 0)) ∧
    ∀ k < 4, 0 ≤ vv (raw b k) + 20 ∧ (k = 0 → hot b ≠ 0 → 16 ≤ vv (raw b k) + 20)) ∨
    (shape b (hot b) ∧ limited (mark b) (hot b) ∧
      ∀ k < 4, starPay (mark b) (hot b) k ≤ vv (raw b k)) := by
  obtain ⟨M,hM,em⟩ := classify H.cod (by rwa [sum_total H.cod])
  have K := List.all_eq_true.mp testNeg M hM
  have E := mask em
  have Z : zone (fTotal (bt M)) (fEE (bt M) 0) (fEE (bt M) 1) = hot b := by
    simp [hot,E.x,E.u,E.v]
  simp only [negTest,Bool.or_eq_true,Bool.and_eq_true,List.all_eq_true,List.mem_range,Z,
    decide_eq_true_eq,free_spec,fShape_spec,E.raw_eq,← E.m,← em 3 (by decide)] at K
  rcases K with ⟨⟨a,b⟩,c⟩|⟨⟨a,b⟩,c⟩
  · exact Or.inl ⟨E.expose a,b,c⟩
  exact Or.inr ⟨E.central a,b,c⟩

lemma Ready.testBound {b} (H : Ready b) {A B z t}
    (h : bound9 A B (cost z) 0 t = true)
    (a : ∀ i < 64, A i = true → b i = true)
    (l : ∀ i < 64, b i = true → B i = true) : (t : ℤ) ≤ raw b z := by
  have E := estimate H h a fun i hi e => Or.inl (l i hi e)
  rw [raw_sum] at E
  omega

lemma Ready.lower {b} (H : Ready b) (hx : 0 ≤ total b) :
    0 ≤ vv (raw b 0) ∧ -11 ≤ vv (raw b 1) ∧ -11 ≤ vv (raw b 2) ∧ -22 ≤ vv (raw b 3) := by
  have E := H.base 0 (by decide)
  have F := H.base 1 (by decide)
  norm_num [raw,amount,vv]
  omega

end OMA.TwoActive

namespace OMA.TwoActive
open Finset

def straight (t : ℕ) := baseB t || triple t
def pureB (t : ℕ) := straight t || firstE t
def unconstrained (_t : ℕ) := true
def late (t : ℕ) := straight t || secondE t || (firstE t && !bt t 2)
def notA (t : ℕ) := !(bt t 0 && !bt t 1 && bt t 2)
def notB (j t : ℕ) := !(bt t 1 && !bt t 0 && bt t j)
def blend (j t : ℕ) := notA t && notB j t

def lower0 (m : ℕ) : ℤ := if Rn m = 0 then 8 else if Rn m ≥ 3 then 0 else 4
def lower1 (m : ℕ) : ℤ := if P m ≥ 2 then 12 else if Rn m = 4 then 7 else 8
def mTest0 (M : ℕ) :=
  let b := bt M
  decide (fTotal b < 0 ∨ lower0 (mark b) ≤ fRaw b 0)
def mTest1 (M : ℕ) :=
  let b := bt M
  decide (lower1 (mark b) ≤ fRaw b 1)
def pTest (M : ℕ) :=
  let b := bt M
  decide (P (mark b) = 0 ∧ (b 62 = true ∨ b 60 = true) ∧ 0 ≤ fRaw b 1)
def pZero (M : ℕ) := decide (P (mark (bt M)) ≠ 1 ∨ (bt M 63 = true ∧ (List.range 64).all (fun t => decide (bt M t = true → bt t 0 = false → pc t ≤ 2)) = true))
def sTest (M : ℕ) :=
  let b := bt M
  decide (mark b = 0 ∧ 0 ≤ fRaw b 3)

def probe (A B : ℕ → Bool) (z : ℕ) (k : ℕ) (test : ℕ → Bool) :=
  run (fun t => (cost z t).toNat) (fun t => (-cost z t).toNat)
    test A (fun t => B t && !A t) 0 k

set_option maxHeartbeats 60000000 in
theorem checkS : probe straight unconstrained 3 4 sTest = true := by decide +kernel
set_option maxHeartbeats 60000000 in
theorem checkL : bound9 late notA (cost 1) 4 0 = true := by decide +kernel
set_option maxHeartbeats 60000000 in
theorem checkP0 : probe pureB unconstrained 0 4 pZero = true := by decide +kernel

def early (t : ℕ) := pureB t || Nat.beq t 62 || secondE t
def later (t : ℕ) := !Nat.beq t 62
set_option maxHeartbeats 60000000 in
theorem checkP1_0 : probe pureB later 1 12 pTest = true := by decide +kernel
set_option maxHeartbeats 60000000 in
theorem checkP1_1 : probe early later 1 12 pTest = true := by decide +kernel
set_option maxHeartbeats 60000000 in
theorem checkM (j : ℕ) (hj : 2 ≤ j) (hj' : j ≤ 3) :
    probe straight (blend j) 0 8 mTest0 = true ∧
    probe straight (blend j) 1 12 mTest1 = true := by
  interval_cases j <;> decide +kernel

end OMA.TwoActive

namespace OMA.TwoActive
open Finset

lemma Ready.search {b A B z k f} (H : Ready b) (h : probe A B z k f = true)
    (a : ∀ i < 64, A i = true → b i = true)
    (l : ∀ i < 64, b i = true → A i = true ∨ B i = true) :
    (k : ℤ) ≤ raw b z ∨ ∃ M, f M = true ∧ Mask b (bt M) := by
  have K (s) (hs : s < 64) (e : b s = true) :
      A s = true ∨ (B s && !A s) = true ∨ False := by
    rcases l s hs e with x|x
    · exact Or.inl x
    cases A s <;> simp [x]
  rcases run_sound (K := fun _ => False) h H.cod.cl (fun _ x => x.elim) a K with r|⟨M,r,e⟩
  · rw [search_value,raw_sum] at r
    left;omega
  · exact Or.inr ⟨M,r,mask fun t ht => Bool.eq_iff_iff.mpr
      ⟨fun x => ((e t ht).2 x).resolve_right id,(e t ht).1⟩⟩

def Allows (b A : ℕ → Bool) := ∀ t < 64, A t = true → b t = true
def Contained (b B : ℕ → Bool) := ∀ t < 64, b t = true → B t = true

lemma Ready.both {b} (H : Ready b) (a : Allows b straight) :
    0 ≤ vv (raw b 3) ∧ (mark b ≠ 0 → 4 ≤ vv (raw b 3)) := by
  rcases H.search checkS a (fun _ _ _ => Or.inr rfl) with g|⟨M,g,e⟩
  · unfold vv;omega
  · simp only [sTest,decide_eq_true_eq,e.raw_eq,← e.m] at g
    exact ⟨vv_nonneg g.2,fun n => (n g.1).elim⟩

lemma Ready.mixed {b} (H : Ready b) (a : Allows b straight) (j : ℕ)
    (hj : 2 ≤ j) (h3 : j ≤ 3) (l : Contained b (blend j)) :
    (0 ≤ total b → lower0 (mark b) ≤ vv (raw b 0)) ∧ lower1 (mark b) ≤ vv (raw b 1) := by
  have E := checkM j hj h3
  constructor
  · intro hx
    have B : lower0 (mark b) ≤ 8 := by unfold lower0;split_ifs <;> decide
    rcases H.search E.1 a (fun i hi e => Or.inr (l i hi e)) with g|⟨M,g,e⟩
    · unfold vv;omega
    simp only [mTest0,decide_eq_true_eq,e.raw_eq,← e.m,fTotal_eq,← e.x] at g
    unfold vv;omega
  · have B : lower1 (mark b) ≤ 12 := by unfold lower1;split_ifs <;> decide
    rcases H.search E.2 a (fun i hi e => Or.inr (l i hi e)) with g|⟨M,g,e⟩
    · unfold vv;omega
    simp only [mTest1,decide_eq_true_eq,e.raw_eq,← e.m] at g
    unfold vv;omega

lemma Ready.hub {b} (H : Ready b) (a : Allows b pureB) :
    (P (mark b) = 1 → vv (raw b 0) < 4 → b 63 = true ∧
      ∀ t < 64, b t = true → bt t 0 = false → pc t ≤ 2) ∧
    (12 ≤ vv (raw b 1) ∨ (P (mark b) = 0 ∧ (b 62 = true ∨ b 60 = true) ∧ 0 ≤ vv (raw b 1))) := by
  constructor
  · intro hp hk
    rcases H.search checkP0 a (fun _ _ _ => Or.inr rfl) with g|⟨M,g,e⟩
    · unfold vv at hk;omega
    simp only [pZero,decide_eq_true_eq,← e.m,List.all_eq_true,List.mem_range] at g
    obtain ⟨e1,e2⟩ := g.resolve_left (by omega)
    exact ⟨(e.all 63 (by decide)).trans e1,fun t ht h => e2 t ht ((e.all t ht).symm.trans h)⟩
  · have K : (12 : ℤ) ≤ raw b 1 ∨ ∃ M, pTest M = true ∧ Mask b (bt M) := by
      by_cases Z : b 62 = true
      · have B : Allows b early := by
          intro i hi e
          simp only [early,Bool.or_eq_true,beq_iff'] at e
          rcases e with (h|rfl)|h
          · exact a i hi h
          · exact Z
          have F : ∀ t < 64, secondE t = true → t = 3 ∨
              ∃ u < 64, pureB u = true ∧ Nat.land 62 u = t := by decide +kernel
          rcases F i hi h with rfl|⟨u,hu,hu',rfl⟩
          · exact a _ hi (by decide)
          exact H.cod.cl 62 u Z (a u hu hu')
        apply H.search checkP1_1 B
        intro i _ _
        by_cases e : i = 62
        · subst i;left;decide
        right
        simp only [later,Bool.not_eq_true',← Bool.not_eq_true,beq_iff',e,not_false_eq_true]
      apply H.search checkP1_0 a
      intro i _ e
      right
      rw [later,Bool.not_eq_true',← Bool.not_eq_true,beq_iff']
      exact fun he => Z (he ▸ e)
    rcases K with g|⟨M,g,e⟩
    · left;unfold vv;omega
    simp only [pTest,decide_eq_true_eq,e.raw_eq,← e.m,← e.all 62 (by decide),← e.all 60 (by decide)] at g
    exact Or.inr ⟨g.1,g.2.1,vv_nonneg g.2.2⟩

end OMA.TwoActive

namespace OMA.TwoActive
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

def leaves (c a : α) (Q : Finset α) := Q \ core2 c a
def col (D : Finset (Finset α)) (c a i : α) := paint (decide ({c,i} ∈ D)) (decide ({a,i} ∈ D))
def tint (D : Finset (Finset α)) (c a : α) (Q : Finset α) :=
  ∑ i ∈ leaves c a Q, tag (col D c a i)
def disc (D : Finset (Finset α)) (R Q : Finset α) (c a : α) :=
  zone (xs D R Q) (ee D Q c) (ee D Q a)
def score (D : Finset (Finset α)) (R Q : Finset α) (c a : α) (z : ℕ) :=
  vv (amount (xs D R Q) (ee D Q c) (ee D Q a) z)
def member3 (D : Finset (Finset α)) (c a i : α) := ({c,a,i} : Finset α) ∈ D
def Trip (D : Finset (Finset α)) (c a : α) (Q : Finset α) :=
  ∀ i ∈ leaves c a Q, member3 D c a i
def Hub (D : Finset (Finset α)) (c a : α) (Q : Finset α) :=
  ∀ i ∈ leaves c a Q, ({c,i} : Finset α) ∈ D

lemma leaves_mem {i} : i ∈ leaves c a Q ↔ i ∈ Q ∧ i ≠ c ∧ i ≠ a := by
  simp [leaves,core2]
lemma leaves_rev (c a : α) (Q) : leaves a c Q = leaves c a Q := by
  rw [leaves,leaves,core2,core2,pair_comm]
lemma Frame.pin (H : Frame D R c a) (hq : Q.card = 6) (incl : core2 c a ⊆ Q)
    (hs : ∀ i ∈ Q, {i} ∈ D) {i j} (hi : i ∈ leaves c a Q) (hj : j ∈ leaves c a Q)
    (hn : i ≠ j) :
    ∃ b f, Window D R c a Q b ∧ En Q f ∧ f 0 = c ∧ f 1 = a ∧
      f 2 = i ∧ f 3 = j ∧ b = code D R Q f := by
  let l := fun x : ℕ => if x = 0 then c else if x = 1 then a else if x = 2 then i else j
  let I := ({c,a,i,j} : Finset α)
  obtain ⟨hi,hic,hia⟩ := leaves_mem.mp hi
  obtain ⟨hj,hjc,hja⟩ := leaves_mem.mp hj
  have K : I.card = 4 := by simp [I,H.ca,hic.symm,hia.symm,hjc.symm,hja.symm,hn]
  have sub : I ⊆ Q := insert_subset (incl (mem_insert_self _ _))
    (insert_subset (incl (mem_insert_of_mem (mem_singleton_self _)))
      (insert_subset hi (singleton_subset_iff.mpr hj)))
  have E : ∀ x < I.card, ∀ y < I.card, l x = l y → x = y := by
    rw [K]
    intro x hx y hy
    interval_cases x <;> interval_cases y <;> simp [l] <;> grind
  have F : ∀ x < I.card, l x ∈ I := by
    rw [K]
    intro x hx
    interval_cases x <;> simp [l,I]
  have G : ∀ k ∈ I, ∃ x < I.card, l x = k := by
    rw [K]
    simp only [I,mem_insert,mem_singleton]
    rintro k (rfl|rfl|rfl|rfl)
    · exact ⟨0,by decide,rfl⟩
    · exact ⟨1,by decide,rfl⟩
    · exact ⟨2,by decide,rfl⟩
    exact ⟨3,by decide,rfl⟩
  obtain ⟨f,h,hf,-⟩ := listing2 sub hq E F G
  rw [K] at hf
  exact ⟨_,f,⟨H,hs,f,h,hf 0 (by decide),hf 1 (by decide),rfl⟩,
    h,hf 0 (by decide),hf 1 (by decide),hf 2 (by decide),hf 3 (by decide),rfl⟩

lemma Window.rate (W : Window D R c a Q b) :
    ee D Q c = EE b 0 ∧ ee D Q a = EE b 1 := by
  obtain ⟨f,h,h0,h1,rfl⟩ := W.enc
  rw [← h0,← h1]
  exact ⟨ee_code W.frame.fam h (by decide : 0 < 6) (W.sub (h.mem (by decide))),
    ee_code W.frame.fam h (by decide : 1 < 6) (W.sub (h.mem (by decide)))⟩

lemma Window.scores (W : Window D R c a Q b) (z) :
    score D R Q c a z = vv (raw b z) := by rw [score,raw,W.val,W.rate.1,W.rate.2]
lemma Window.discs (W : Window D R c a Q b) :
    disc D R Q c a = hot b := by rw [disc,hot,W.val,W.rate.1,W.rate.2]
end OMA.TwoActive

namespace OMA.TwoActive
open Finset
variable {α : Type*} [DecidableEq α]
variable {D : Finset (Finset α)} {R Q : Finset α} {c a : α} {b : ℕ → Bool} {f : ℕ → α}

lemma En.leaf (H : En Q f) (h0 : f 0 = c) (h1 : f 1 = a) {j : ℕ} (hj : j < 6)
    (h2 : 2 ≤ j) : f j ∈ leaves c a Q :=
  leaves_mem.mpr ⟨H.mem hj,fun e => by have := H.inj j hj 0 (by decide) (e.trans h0.symm); omega,
    fun e => by have := H.inj j hj 1 (by decide) (e.trans h1.symm);omega⟩

lemma En.idx (H : En Q f) (h0 : f 0 = c) (h1 : f 1 = a) {i}
    (hi : i ∈ leaves c a Q) : ∃ j < 6, 2 ≤ j ∧ f j = i := by
  obtain ⟨hi,hc,ha⟩ := leaves_mem.mp hi
  obtain ⟨j,hj,h⟩ := H.ex hi
  refine ⟨j,hj,?_,h⟩
  have n : j ≠ 0 := fun u => hc (h.symm.trans (u ▸ h0))
  have m : j ≠ 1 := fun u => ha (h.symm.trans (u ▸ h1))
  omega

lemma emb_first (f : ℕ → α) (j : ℕ) (hj : j < 6) (h2 : 2 ≤ j) :
    emb f (1+2^j) = {f 0,f j} := by
  have E : (range 6).filter (fun i => bt (1+2^j) i = true) = {0,j} := by
    interval_cases j <;> decide
  simp [emb,E]
lemma emb_second (f : ℕ → α) (j : ℕ) (hj : j < 6) (h2 : 2 ≤ j) :
    emb f (2+2^j) = {f 1,f j} := by
  have E : (range 6).filter (fun i => bt (2+2^j) i = true) = {1,j} := by
    interval_cases j <;> decide
  simp [emb,E]
lemma emb_tri (f : ℕ → α) (j : ℕ) (hj : j < 6) (h2 : 2 ≤ j) :
    emb f (3+2^j) = {f 0,f 1,f j} := by
  have E : (range 6).filter (fun i => bt (3+2^j) i = true) = {0,1,j} := by
    interval_cases j <;> decide
  simp [emb,E]

lemma Window.color (W : Window D R c a Q b) (H : En Q f) (h0 : f 0 = c)
    (h1 : f 1 = a) (e : b = code D R Q f) (j) (hj : j < 6) (h2 : 2 ≤ j) :
    col D c a (f j) = typ b j := by
  rw [typ,e,col]
  have F (s) : code D R Q f s = decide (emb f s ∈ D) := by
    apply Bool.eq_iff_iff.mpr; simp only [W.live H,decide_eq_true_eq]
  rw [F,F,emb_first _ _ hj h2,emb_second _ _ hj h2,h0,h1]

lemma Window.tints (W : Window D R c a Q b) : tint D c a Q = mark b := by
  obtain ⟨f,H,h0,h1,rfl⟩ := W.enc
  let L := ({2,3,4,5} : Finset ℕ)
  have E (j) : j ∈ L ↔ j < 6 ∧ 2 ≤ j := by simp [L];omega
  have T : tint D c a Q = ∑ j ∈ L, tag (typ (code D R Q f) j) := by
    symm
    refine sum_bij (fun j _ => f j) (fun j hj => H.leaf h0 h1 ((E j).mp hj).1
      ((E j).mp hj).2) (fun i hi j hj => H.inj i ((E i).mp hi).1 j ((E j).mp hj).1) ?_ ?_
    · intro i hi
      obtain ⟨j,hj,h2,e⟩ := H.idx h0 h1 hi
      exact ⟨j,(E j).mpr ⟨hj,h2⟩,e⟩
    · intro j hj
      rw [W.color H h0 h1 rfl j ((E j).mp hj).1 ((E j).mp hj).2]
  rw [T]
  simp [L,mark,code4,add_assoc]

lemma Window.trips (W : Window D R c a Q b) :
    (∀ t < 64, triple t = true → b t = true) ↔ Trip D c a Q := by
  obtain ⟨f,H,h0,h1,rfl⟩ := W.enc
  constructor
  · intro h i hi
    obtain ⟨j,hj,h2,rfl⟩ := H.idx h0 h1 hi
    have V := h (3+2^j) (by interval_cases j <;> decide) (by interval_cases j <;> decide)
    rwa [W.live H,emb_tri _ j hj h2,h0,h1] at V
  · intro h t ht e
    have F : ∀ t < 64, triple t = true → ∃ j < 6, 2 ≤ j ∧ t = 3+2^j := by decide +kernel
    obtain ⟨j,hj,h2,rfl⟩ := F t ht e
    rw [W.live H,emb_tri _ j hj h2,h0,h1]
    exact h _ (H.leaf h0 h1 hj h2)

end OMA.TwoActive

namespace OMA.TwoActive
open Finset
variable {α : Type*} [DecidableEq α]

structure Place (D : Finset (Finset α)) (R Q : Finset α) (c a : α) : Prop where
  fr : Frame D R c a
  size : Q.card = 6
  sub : core2 c a ⊆ Q
  live : ∀ i ∈ Q, {i} ∈ D

variable {D : Finset (Finset α)} {R Q : Finset α} {c a : α} {b : ℕ → Bool}
lemma trip_rev (H : Trip D c a Q) : Trip D a c Q := by
  rw [Trip,leaves_rev]
  intro i hi
  rw [member3,insert_comm]
  exact H i hi
lemma Place.rev (A : Place D R Q c a) : Place D R Q a c :=
  ⟨⟨A.fr.fam,A.fr.ca.symm⟩,A.size,by rw [core2,pair_comm];exact A.sub,A.live⟩
lemma Place.four (A : Place D R Q c a) : (leaves c a Q).card = 4 := by
  rw [leaves,card_sdiff_of_subset A.sub,A.size,A.fr.card]
lemma Place.win (A : Place D R Q c a) : ∃ b, Window D R c a Q b :=
  A.fr.window A.size A.sub A.live
lemma Place.pin (A : Place D R Q c a) {i} (hi : i ∈ leaves c a Q) :
    ∃ b f, Window D R c a Q b ∧ En Q f ∧ f 0 = c ∧ f 1 = a ∧ f 2 = i ∧ b = code D R Q f := by
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < ((leaves c a Q).erase i).card by
    rw [card_erase_of_mem hi,A.four];decide)
  obtain ⟨b,f,W,H,e0,e1,e2,-,e⟩ := A.fr.pin A.size A.sub A.live hi (mem_erase.mp hj).2
    (mem_erase.mp hj).1.symm
  exact ⟨b,f,W,H,e0,e1,e2,e⟩

lemma Place.core (A : Place D R Q c a) (T : Trip D c a Q) : core2 c a ∈ D := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (leaves c a Q).card by rw [A.four];decide)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < ((leaves c a Q).erase i).card by
    rw [card_erase_of_mem hi,A.four];decide)
  have E := A.fr.fam.cl _ (T i hi) _ (T j (mem_erase.mp hj).2)
  have J : ({c,a,i} : Finset α) ∩ {c,a,j} = core2 c a := by
    have := (mem_erase.mp hj).1
    ext x; simp [core2];grind
  rwa [J] at E

lemma disc_lt (D : Finset (Finset α)) (R Q : Finset α) (c a) : disc D R Q c a < 4 :=
  zone_le _ _ _
lemma score_rev (D : Finset (Finset α)) (R Q : Finset α) (c a z) (hz : z < 4) :
    score D R Q a c (mirror z) = score D R Q c a z := by
  rw [score,score,amount_flip _ _ _ _ hz]
lemma disc_rev (D : Finset (Finset α)) (R Q : Finset α) (c a) :
    disc D R Q a c = mirror (disc D R Q c a) :=
  zone_flip _ _ _

def colorSet (D : Finset (Finset α)) (c a : α) (Q : Finset α) (k : ℕ) :=
  (leaves c a Q).filter fun i => col D c a i = k
lemma color_mem {i k} : i ∈ colorSet D c a Q k ↔ i ∈ leaves c a Q ∧ col D c a i = k :=
  mem_filter
lemma color_rev (D : Finset (Finset α)) (c a : α) (Q : Finset α) (k : ℕ) :
    colorSet D a c Q (mirror k) = colorSet D c a Q k := by
  ext i
  simp only [color_mem,leaves_rev c a Q,col]
  have F (x y) : paint y x = mirror k ↔ paint x y = k := by
    have E : ∀ i, mirror (mirror i) = i := by intro i;unfold mirror;split_ifs <;> omega
    have J : paint y x = mirror (paint x y) := by cases x <;> cases y <;> decide
    rw [J,Function.LeftInverse.injective (show Function.LeftInverse mirror mirror from E) |>.eq_iff]
  rw [F]
lemma tint_eq (D : Finset (Finset α)) (c a : α) (Q : Finset α) :
    tint D c a Q = (colorSet D c a Q 1).card + 9 * (colorSet D c a Q 2).card +
      81 * (colorSet D c a Q 0).card := by
  have E (k : ℕ) : (colorSet D c a Q k).card =
      ∑ i ∈ leaves c a Q, if col D c a i = k then (1:ℕ) else 0 := by
    rw [← sum_filter];simp [colorSet]
  rw [E,E,E,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,tint]
  refine sum_congr rfl fun i _ => ?_
  unfold tag;split_ifs <;> omega
lemma counts (A : Place D R Q c a) :
    P (tint D c a Q) = (colorSet D c a Q 1).card ∧
    Qn (tint D c a Q) = (colorSet D c a Q 2).card ∧
    Rn (tint D c a Q) = (colorSet D c a Q 0).card := by
  have E (k) : (colorSet D c a Q k).card ≤ 4 := by
    rw [← A.four]
    exact card_le_card (filter_subset _ _)
  have := E 1
  have := E 2
  rw [tint_eq,P,Qn,Rn]
  omega

end OMA.TwoActive

namespace OMA.TwoActive
open Finset
variable {α : Type*} [DecidableEq α]
variable {D : Finset (Finset α)} {R Q : Finset α} {c a i : α} {b : ℕ → Bool}

lemma col_lt (D : Finset (Finset α)) (c a i) : col D c a i < 4 := by
  unfold col paint; split_ifs <;> decide
lemma col_zero : col D c a i = 0 ↔ ({c,i} : Finset α) ∉ D ∧ ({a,i} : Finset α) ∉ D := by
  unfold col paint
  by_cases h : ({c,i} : Finset α) ∈ D <;> by_cases k : ({a,i} : Finset α) ∈ D <;> simp [h,k]
lemma col_one : col D c a i = 1 ↔ ({c,i} : Finset α) ∈ D ∧ ({a,i} : Finset α) ∉ D := by
  unfold col paint
  by_cases h : ({c,i} : Finset α) ∈ D <;> by_cases k : ({a,i} : Finset α) ∈ D <;> simp [h,k]
lemma col_two : col D c a i = 2 ↔ ({c,i} : Finset α) ∉ D ∧ ({a,i} : Finset α) ∈ D := by
  unfold col paint
  by_cases h : ({c,i} : Finset α) ∈ D <;> by_cases k : ({a,i} : Finset α) ∈ D <;> simp [h,k]

lemma missing (_A : Place D R Q c a) {k} (h : 0 < (colorSet D c a Q k).card) :
    ∃ i ∈ leaves c a Q, col D c a i = k := by
  obtain ⟨i,hi⟩ := card_pos.mp h
  exact ⟨i,color_mem.mp hi⟩
lemma present (hi : i ∈ leaves c a Q) {k} (h : col D c a i = k) :
    0 < (colorSet D c a Q k).card := card_pos.mpr ⟨i,color_mem.mpr ⟨hi,h⟩⟩
lemma hub_test (A : Place D R Q c a) :
    Hub D c a Q ↔ Qn (tint D c a Q) = 0 ∧ Rn (tint D c a Q) = 0 := by
  rw [(counts A).2.1,(counts A).2.2]
  constructor
  · intro h
    constructor
    · by_contra! h2
      obtain ⟨i,hi,e⟩ := missing A (Nat.pos_of_ne_zero h2)
      exact (col_two.mp e).1 (h i hi)
    by_contra! h0
    obtain ⟨i,hi,e⟩ := missing A (Nat.pos_of_ne_zero h0)
    exact (col_zero.mp e).1 (h i hi)
  rintro ⟨h2,h0⟩ i hi
  by_contra n
  by_cases e : ({a,i} : Finset α) ∈ D
  · have := present hi (col_two.mpr ⟨n,e⟩)
    omega
  have := present hi (col_zero.mpr ⟨n,e⟩)
  omega

lemma P_rev (A : Place D R Q c a) : P (tint D a c Q) = Qn (tint D c a Q) := by
  rw [(counts A.rev).1,(counts A).2.1]
  exact congrArg Finset.card (color_rev D c a Q 2)
lemma Q_rev (A : Place D R Q c a) : Qn (tint D a c Q) = P (tint D c a Q) := by
  rw [P_rev A.rev]
lemma R_rev (A : Place D R Q c a) : Rn (tint D a c Q) = Rn (tint D c a Q) := by
  rw [(counts A.rev).2.2,(counts A).2.2]
  exact congrArg Finset.card (color_rev D c a Q 0)

lemma hub_test_rev (A : Place D R Q c a) :
    Hub D a c Q ↔ P (tint D c a Q) = 0 ∧ Rn (tint D c a Q) = 0 := by
  rw [hub_test A.rev,Q_rev A,R_rev A]
lemma tint_zero (A : Place D R Q c a) :
    tint D c a Q = 0 ↔ Hub D c a Q ∧ Hub D a c Q := by
  rw [hub_test A,hub_test_rev A]
  unfold P Qn Rn
  omega
lemma t_bounds (A : Place D R Q c a) :
    P (tint D c a Q) ≤ 4 ∧ Qn (tint D c a Q) ≤ 4 ∧ Rn (tint D c a Q) ≤ 4 := by
  have E (k) : (colorSet D c a Q k).card ≤ 4 := by
    rw [← A.four]
    exact card_le_card (filter_subset _ _)
  rw [(counts A).1,(counts A).2.1,(counts A).2.2]
  exact ⟨E _,E _,E _⟩

lemma all_zero (A : Place D R Q c a) (h : Rn (tint D c a Q) = 4) :
    ∀ j ∈ leaves c a Q, col D c a j = 0 := by
  rw [(counts A).2.2,← A.four] at h
  have E : colorSet D c a Q 0 = leaves c a Q :=
    eq_of_subset_of_card_le (filter_subset _ _) h.ge
  exact fun j hj => (color_mem.mp (E.symm ▸ hj : j ∈ colorSet D c a Q 0)).2

lemma notHub (A : Place D R Q c a) (h : ¬Hub D c a Q) (g : ¬Hub D a c Q) :
    (∃ i ∈ leaves c a Q, col D c a i = 0) ∨
    (∃ i ∈ leaves c a Q, col D c a i = 2) ∧ (∃ i ∈ leaves c a Q, col D c a i = 1) := by
  rw [hub_test A,(counts A).2.1,(counts A).2.2] at h
  rw [hub_test_rev A,(counts A).1,(counts A).2.2] at g
  by_cases e : 0 < (colorSet D c a Q 0).card
  · exact Or.inl (missing A e)
  exact Or.inr ⟨missing A (by omega),missing A (by omega)⟩

lemma Trip.keep (A : Place D R Q c a) (T : Trip D c a Q) (hi : i ∈ leaves c a Q)
    (n : ({c,i} : Finset α) ∉ D) {V} (hV : V ∈ D) (hc : c ∈ V) (hn : a ∉ V) :
    i ∉ V := by
  intro hi'
  have E := A.fr.fam.cl _ (T i hi) _ hV
  have J : ({c,a,i} : Finset α) ∩ V = {c,i} := by
    ext x; simp;grind
  exact n (J ▸ E)

end OMA.TwoActive

namespace OMA.TwoActive
open Finset
variable {α : Type*} [DecidableEq α]

def smallAt (D : Finset (Finset α)) (Q : Finset α) (i : α) : Prop :=
  ∀ T ∈ D, T ⊆ Q → i ∉ T → T.card ≤ 2
def exposes (D : Finset (Finset α)) (c a i : α) (Q : Finset α) : Prop :=
  Q ∈ D ∧ i ∈ leaves c a Q ∧ smallAt D Q i
def bare (D : Finset (Finset α)) (c a : α) (Q : Finset α) : Prop :=
  ∃ i, exposes D c a i Q
def tiny (D : Finset (Finset α)) (Q : Finset α) : Prop :=
  ∀ T ∈ D, T ⊆ Q → T.card ≤ 3
def largeAt (D : Finset (Finset α)) (Q : Finset α) (i : α) : Prop :=
  ∃ T ∈ D, T ⊆ Q ∧ i ∉ T ∧ 4 ≤ T.card
def center (D : Finset (Finset α)) (R Q : Finset α) (c a : α) : Prop :=
  Q ∈ D ∧ core2 c a ∈ D ∧ Trip D c a Q ∧ (∀ i ∈ leaves c a Q, largeAt D Q i) ∧
    (disc D R Q c a ≠ 2 → smallAt D Q c) ∧ (disc D R Q c a ≠ 1 → smallAt D Q a) ∧
    limited (tint D c a Q) (disc D R Q c a) ∧
    ∀ k < 4, starPay (tint D c a Q) (disc D R Q c a) k ≤ score D R Q c a k

variable {D : Finset (Finset α)} {R Q : Finset α} {c a i : α} {b : ℕ → Bool} {f : ℕ → α}

lemma Window.allset (W : Window D R c a Q b) : b 63 = true ↔ Q ∈ D := by
  obtain ⟨f,H,-,-,rfl⟩ := W.enc
  rw [W.live H,emb,show (range 6).filter (fun i => bt 63 i = true) = range 6 by decide,H.img]

lemma Window.small (W : Window D R c a Q b) (H : En Q f) (e : b = code D R Q f)
    {j} (hj : j < 6) (h : ∀ t < 64, b t = true → bt t j = false → pc t ≤ 2) :
    smallAt D Q (f j) := by
  intro T hd ht hn
  obtain ⟨t,hu,et⟩ := H.emb_surj ht
  rw [← et,card_emb H hu]
  apply h t hu
  · rw [e,W.live H,et];exact hd
  rw [← Bool.not_eq_true,← H.mem_emb hj,et]
  exact hn

lemma Window.above (W : Window D R c a Q b) (H : En Q f) (e : b = code D R Q f)
    {j} (hj : j < 6) (h : ∃ t < 64, b t = true ∧ bt t j = false ∧ 4 ≤ pc t) :
    largeAt D Q (f j) := by
  obtain ⟨t,ht,he,hn,hp⟩ := h
  rw [e,W.live H] at he
  exact ⟨_,he,H.emb_sub _,by rw [H.mem_emb hj];simp [hn],by rwa [card_emb H ht]⟩

lemma Window.outside (W : Window D R c a Q b) (E : external b) : bare D c a Q := by
  obtain ⟨h63,j,hj,h2,e⟩ := E
  obtain ⟨f,H,h0,h1,eh⟩ := W.enc
  exact ⟨_,W.allset.mp h63,H.leaf h0 h1 hj h2,W.small H eh hj e⟩

lemma Window.inside (W : Window D R c a Q b) (E : shape b (hot b)) (L : limited (mark b) (hot b))
    (p : ∀ k < 4, starPay (mark b) (hot b) k ≤ vv (raw b k)) : center D R Q c a := by
  obtain ⟨h63,h3,hT,hj,he⟩ := E
  obtain ⟨f,H,h0,h1,eh⟩ := W.enc
  refine ⟨W.allset.mp h63,W.form.mp h3,W.trips.mp hT,?_,?_,?_,
    by rwa [W.discs,W.tints],fun k hk => by rw [W.discs,W.tints,W.scores];exact p k hk⟩
  · intro i hi
    obtain ⟨j,hq,h2,rfl⟩ := H.idx h0 h1 hi
    exact W.above H eh hq (hj j hq h2)
  · rw [W.discs]
    intro hn
    rw [← h0]
    apply W.small H eh (by decide)
    intro t ht hb hm
    by_contra! h
    have := (he t ht hb h).1 hn
    simp [hm] at this
  rw [W.discs]
  intro hn
  rw [← h1]
  apply W.small H eh (by decide)
  intro t ht hb hm
  by_contra! h
  have := (he t ht hb h).2 hn
  simp [hm] at this

lemma Place.classes (A : Place D R Q c a) (n : xs D R Q < 0) :
    (bare D c a Q ∧ (disc D R Q c a ≤ 2 ∧ (core2 c a ∈ D → disc D R Q c a = 0)) ∧
    ∀ k < 4, 0 ≤ score D R Q c a k + 20 ∧
      (k = 0 → disc D R Q c a ≠ 0 → 16 ≤ score D R Q c a k + 20)) ∨ center D R Q c a := by
  obtain ⟨b,W⟩ := A.win
  rw [W.val] at n
  rcases W.ready.class n with ⟨e,z,p⟩|⟨E,L,p⟩
  · left
    simp only [W.discs,← W.form,W.scores]
    exact ⟨W.outside e,z,p⟩
  exact Or.inr (W.inside E L p)

lemma Place.noBare (A : Place D R Q c a) (T : Trip D c a Q) : ¬ bare D c a Q := by
  rintro ⟨i,-,hi,F⟩
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < ((leaves c a Q).erase i).card by
    rw [card_erase_of_mem hi,A.four];decide)
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  obtain ⟨hj',hjc,hja⟩ := leaves_mem.mp hj
  obtain ⟨-,hic,hia⟩ := leaves_mem.mp hi
  have H : ({c,a,j} : Finset α) ⊆ Q := insert_subset (A.sub (mem_insert_self _ _))
    (insert_subset (A.sub (mem_insert_of_mem (mem_singleton_self _))) (singleton_subset_iff.mpr hj'))
  have K := F _ (T _ hj) H (by simp [hic,hia,hne.symm])
  simp [A.fr.ca,hjc.symm,hja.symm] at K

lemma Place.dichotomy (A : Place D R Q c a) (T : Trip D c a Q) :
    (disc D R Q c a = 0 ∧ 0 ≤ score D R Q c a 0 ∧ -11 ≤ score D R Q c a 1 ∧
      -11 ≤ score D R Q c a 2 ∧ -22 ≤ score D R Q c a 3) ∨ center D R Q c a := by
  by_cases n : xs D R Q < 0
  · exact Or.inr ((A.classes n).resolve_left (fun h => A.noBare T h.1))
  obtain ⟨b,W⟩ := A.win
  left
  refine ⟨by simp [disc,zone,n],?_⟩
  simp only [W.scores]
  exact W.ready.lower (by rw [W.val] at n;omega)

end OMA.TwoActive

namespace OMA.TwoActive
open Finset
variable {α : Type*} [DecidableEq α]
variable {D : Finset (Finset α)} {R Q : Finset α} {c a i : α} {b : ℕ → Bool} {f : ℕ → α}

lemma Window.begin (W : Window D R c a Q b) (h : core2 c a ∈ D) :
    Allows b baseB := by
  intro t ht e
  simp only [baseB,Bool.or_eq_true,beq_iff'] at e
  rcases e with e|rfl
  · exact W.ready.init t ht e
  exact W.form.mpr h

lemma Window.plain (W : Window D R c a Q b) (A : Place D R Q c a) (T : Trip D c a Q) :
    Allows b straight := by
  intro t ht e
  rcases Bool.or_eq_true _ _ |>.mp e with e|e
  · exact W.begin (A.core T) t ht e
  exact W.trips.mpr T t ht e

lemma Window.first (W : Window D R c a Q b) (t : ℕ) (ht : t < 64) (e : firstE t = true)
    (h : core2 c a ∈ D) (H : En Q f) (h0 : f 0 = c) (_h1 : f 1 = a) (E : b = code D R Q f)
    (p : ∀ j < 6, 2 ≤ j → t = 1+2^j → ({c,f j} : Finset α) ∈ D) : b t = true := by
  have K : ∀ t < 64, firstE t = true → t = 3 ∨ ∃ j < 6, 2 ≤ j ∧ t = 1+2^j := by decide +kernel
  rcases K t ht e with rfl|⟨j,hj,h2,rfl⟩
  · exact W.form.mpr h
  rw [E,W.live H,emb_first f j hj h2,h0]
  exact p j hj h2 rfl
lemma Window.second (W : Window D R c a Q b) (t : ℕ) (ht : t < 64) (e : secondE t = true)
    (h : core2 c a ∈ D) (H : En Q f) (_h0 : f 0 = c) (h1 : f 1 = a) (E : b = code D R Q f)
    (p : ∀ j < 6, 2 ≤ j → t = 2+2^j → ({a,f j} : Finset α) ∈ D) : b t = true := by
  have K : ∀ t < 64, secondE t = true → t = 3 ∨ ∃ j < 6, 2 ≤ j ∧ t = 2+2^j := by decide +kernel
  rcases K t ht e with rfl|⟨j,hj,h2,rfl⟩
  · exact W.form.mpr h
  rw [E,W.live H,emb_second f j hj h2,h1]
  exact p j hj h2 rfl

lemma Window.missingFirst (W : Window D R c a Q b) (A : Place D R Q c a) (T : Trip D c a Q)
    (H : En Q f) (h0 : f 0 = c) (h1 : f 1 = a) (E : b = code D R Q f)
    (n : ({c,f 2} : Finset α) ∉ D) : Contained b notA := by
  intro t ht e
  rw [E,W.live H] at e
  rw [notA,Bool.not_eq_true',← Bool.not_eq_true]
  simp only [Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,← H.mem_emb (by decide : 0 < 6),
    ← H.mem_emb (by decide : 1 < 6),← H.mem_emb (by decide : 2 < 6),h0,h1]
  exact fun g => T.keep A (H.leaf h0 h1 (by decide : 2 < 6) le_rfl) n e g.1.1 g.1.2 g.2

lemma Window.missingSecond (W : Window D R c a Q b) (A : Place D R Q c a) (T : Trip D c a Q)
    (H : En Q f) (h0 : f 0 = c) (h1 : f 1 = a) (E : b = code D R Q f)
    (j : ℕ) (hj : j < 6) (hj' : 2 ≤ j) (n : ({a,f j} : Finset α) ∉ D) : Contained b (notB j) := by
  intro t ht e
  rw [E,W.live H] at e
  rw [notB,Bool.not_eq_true',← Bool.not_eq_true]
  simp only [Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,← H.mem_emb (by decide : 0 < 6),
    ← H.mem_emb (by decide : 1 < 6),← H.mem_emb hj,h0,h1]
  have F : f j ∈ leaves a c Q := by rw [leaves_rev];exact H.leaf h0 h1 hj hj'
  exact fun g => (trip_rev T).keep A.rev F n e g.1.1 g.1.2 g.2
end OMA.TwoActive

namespace OMA.TwoActive
open Finset
variable {α : Type*} [DecidableEq α]
variable {D : Finset (Finset α)} {R Q : Finset α} {c a i : α} {b : ℕ → Bool} {f : ℕ → α}

lemma Place.mix (A : Place D R Q c a) (T : Trip D c a Q)
    (n : ¬Hub D c a Q) (m : ¬Hub D a c Q) :
    (0 ≤ xs D R Q → lower0 (tint D c a Q) ≤ score D R Q c a 0) ∧
    lower1 (tint D c a Q) ≤ score D R Q c a 1 := by
  have E : ∃ b j, Window D R c a Q b ∧ 2 ≤ j ∧ j ≤ 3 ∧ Contained b (blend j) := by
    rcases notHub A n m with ⟨i,hi,e⟩|⟨⟨i,hi,e⟩,j,hj,e'⟩
    · obtain ⟨b,f,W,H,e0,e1,e2,e3⟩ := A.pin hi
      obtain ⟨x,y⟩ := col_zero.mp e
      rw [← e2] at x y
      exact ⟨b,2,W,le_rfl,by decide,fun t ht h => Bool.and_eq_true _ _ |>.mpr
        ⟨W.missingFirst A T H e0 e1 e3 x t ht h,
        W.missingSecond A T H e0 e1 e3 2 (by decide) le_rfl y t ht h⟩⟩
    have ij : i ≠ j := by intro h;subst j;omega
    obtain ⟨b,f,W,H,e0,e1,e2,e3,e4⟩ := A.fr.pin A.size A.sub A.live hi hj ij
    have x := (col_two.mp e).1
    have y := (col_one.mp e').2
    rw [← e2] at x
    rw [← e3] at y
    exact ⟨b,3,W,by decide,le_rfl,fun t ht h => Bool.and_eq_true _ _ |>.mpr
      ⟨W.missingFirst A T H e0 e1 e4 x t ht h,
      W.missingSecond A T H e0 e1 e4 3 (by decide) (by decide) y t ht h⟩⟩
  obtain ⟨b,j,W,h2,h3,hb⟩ := E
  rw [W.val,W.tints,W.scores,W.scores]
  exact W.ready.mixed (W.plain A T) j h2 h3 hb

lemma Place.pure (A : Place D R Q c a) (T : Trip D c a Q) (h : Hub D c a Q) :
    (P (tint D c a Q) = 1 → score D R Q c a 0 < 4 → Q ∈ D ∧ smallAt D Q c) ∧
    (12 ≤ score D R Q c a 1 ∨ (P (tint D c a Q) = 0 ∧ largeAt D Q c ∧ 0 ≤ score D R Q c a 1)) := by
  obtain ⟨b,W⟩ := A.win
  obtain ⟨f,H,h0,h1,e⟩ := W.enc
  have K : Allows b pureB := by
    intro t ht hb
    rcases Bool.or_eq_true _ _ |>.mp hb with hs|hs
    · exact W.plain A T t ht hs
    exact W.first t ht hs (A.core T) H h0 h1 e (fun j hj h2 _ => h _ (H.leaf h0 h1 hj h2))
  obtain ⟨p,g⟩ := W.ready.hub K
  rw [W.tints,W.scores,W.scores]
  constructor
  · intro hp hk
    obtain ⟨p1,p2⟩ := p hp hk
    exact ⟨W.allset.mp p1,by rw [← h0]; exact W.small H e (by decide) p2⟩
  rcases g with g|⟨g,g',g''⟩
  · exact Or.inl g
  refine Or.inr ⟨g,?_,g''⟩
  rw [← h0]
  apply W.above H e (by decide)
  rcases g' with g'|g'
  · exact ⟨62,by decide,g',by decide,by decide⟩
  exact ⟨60,by decide,g',by decide,by decide⟩

lemma Place.solid (A : Place D R Q c a) (T : Trip D c a Q) :
    0 ≤ score D R Q c a 3 ∧ (tint D c a Q ≠ 0 → 4 ≤ score D R Q c a 3) := by
  obtain ⟨b,W⟩ := A.win
  rw [W.scores,W.tints]
  exact W.ready.both (W.plain A T)

lemma Place.one (A : Place D R Q c a) (T : Trip D c a Q)
    (h : Hub D a c Q) (p : Qn (tint D c a Q) = 1) : -4 ≤ score D R Q c a 1 := by
  rw [(counts A).2.1] at p
  obtain ⟨i,hi⟩ := card_eq_one.mp p
  have E : i ∈ colorSet D c a Q 2 := hi.symm ▸ mem_singleton_self _
  obtain ⟨hi',e⟩ := color_mem.mp E
  obtain ⟨b,f,W,H,e0,e1,e2,e3⟩ := A.pin hi'
  have y := (col_two.mp e).1
  rw [← e2] at y
  have K : Allows b late := by
    intro t ht hb
    simp only [late,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at hb
    rcases hb with (hs|hs)|⟨hs,hn⟩
    · exact W.plain A T t ht hs
    · exact W.second t ht hs (A.core T) H e0 e1 e3 fun j hj h2 _ =>
        h _ (by rw [leaves_rev];exact H.leaf e0 e1 hj h2)
    apply W.first t ht hs (A.core T) H e0 e1 e3
    intro j hj h2 he
    have HJ := H.leaf e0 e1 hj h2
    by_contra v
    have C : f j ∈ colorSet D c a Q 2 := color_mem.mpr ⟨HJ,col_two.mpr ⟨v,h _ (by
      rw [leaves_rev];exact HJ)⟩⟩
    rw [hi,mem_singleton] at C
    have := H.inj j hj 2 (by decide) (C.trans e2.symm)
    subst j;subst t;contradiction
  have B := W.missingFirst A T H e0 e1 e3 y
  have V := estimate W.ready checkL K (fun t ht e => Or.inl (B t ht e))
  rw [raw_sum] at V
  rw [W.scores]
  unfold vv;omega

lemma Place.mix_pos (A : Place D R Q c a) (T : Trip D c a Q)
    (p : 0 < P (tint D c a Q)) (q : 0 < Qn (tint D c a Q))
    (r : Rn (tint D c a Q) = 0) : disc D R Q c a = 0 ∧ 8 ≤ score D R Q c a 0 := by
  have L : ¬Hub D c a Q := by rw [hub_test A];omega
  have M : ¬Hub D a c Q := by rw [hub_test_rev A];omega
  have E : 0 ≤ xs D R Q := by
    by_contra! h
    obtain ⟨-,-,-,-,-,-,z,-⟩ := (A.classes h).resolve_left (fun e => A.noBare T e.1)
    unfold limited at z
    omega
  exact ⟨by simp [disc,zone,not_lt.mpr E],by simpa [lower0,r] using (A.mix T L M).1 E⟩
end OMA.TwoActive

namespace OMA.TwoActive
open Finset
variable {α : Type*} [DecidableEq α]
variable {D : Finset (Finset α)} {R Q : Finset α} {c a i : α} {b : ℕ → Bool} {f : ℕ → α}

def mixable (m : ℕ) := 0 < Rn m ∨ (0 < P m ∧ 0 < Qn m)
instance (m : ℕ) : Decidable (mixable m) := by unfold mixable;infer_instance
def oneRate (p q r : ℕ) : ℤ :=
  if 0 < r ∨ (0 < p ∧ 0 < q) then if p ≥ 2 then 12 else if r = 4 then 7 else 8
  else if q = 0 then if p = 0 then 0 else 12
  else if q = 1 then -4 else -11
def flat (m z : ℕ) : ℤ :=
  if z = 0 then if mixable m then lower0 m else 0
  else if z = 1 then oneRate (P m) (Qn m) (Rn m)
  else if z = 2 then oneRate (Qn m) (P m) (Rn m)
  else if mixable m then 4 else 0
def rate (m z k : ℕ) : ℤ := if z = 0 then flat m k else starPay m z k

lemma mixable_iff (A : Place D R Q c a) :
    mixable (tint D c a Q) ↔ ¬Hub D c a Q ∧ ¬Hub D a c Q := by
  rw [mixable,hub_test A,hub_test_rev A];omega

lemma Place.single (A : Place D R Q c a) (T : Trip D c a Q) (hx : 0 ≤ xs D R Q) :
    oneRate (P (tint D c a Q)) (Qn (tint D c a Q)) (Rn (tint D c a Q)) ≤
      score D R Q c a 1 := by
  by_cases m : mixable (tint D c a Q)
  · obtain ⟨n,k⟩ := (mixable_iff A).mp m
    unfold oneRate
    unfold mixable at m
    rw [if_pos m]
    exact (A.mix T n k).2
  unfold oneRate
  unfold mixable at m
  rw [if_neg m]
  by_cases q : Qn (tint D c a Q) = 0
  · have H := (hub_test A).mpr ⟨q,by omega⟩
    rw [if_pos q]
    rcases (A.pure T H).2 with g|⟨g,-,g'⟩
    · split_ifs <;> omega
    rw [if_pos g];exact g'
  rw [if_neg q]
  by_cases q1 : Qn (tint D c a Q) = 1
  · rw [if_pos q1]
    exact A.one T ((hub_test_rev A).mpr (by omega)) q1
  rw [if_neg q1]
  obtain ⟨b,W⟩ := A.win
  rw [W.scores]
  exact (W.ready.lower (by rwa [W.val] at hx)).2.1

lemma Place.chart (A : Place D R Q c a) (T : Trip D c a Q) :
    (disc D R Q c a = 0 ∨ limited (tint D c a Q) (disc D R Q c a)) ∧
    ∀ z < 4, rate (tint D c a Q) (disc D R Q c a) z ≤ score D R Q c a z := by
  by_cases hx : xs D R Q < 0
  · obtain ⟨-,-,-,-,-,-,z,g⟩ := (A.classes hx).resolve_left (fun e => A.noBare T e.1)
    have N : disc D R Q c a ≠ 0 := by unfold limited at z;omega
    exact ⟨Or.inr z,fun k hk => by rw [rate,if_neg N];exact g k hk⟩
  have E : disc D R Q c a = 0 := by simp [disc,zone,hx]
  refine ⟨Or.inl E,fun z hz => ?_⟩
  rw [E,rate,if_pos rfl]
  interval_cases z
  · simp only [flat,if_true]
    split
    · next m =>
      obtain ⟨x,y⟩ := (mixable_iff A).mp m
      exact (A.mix T x y).1 (le_of_not_gt hx)
    simp [score,amount,vv]
    omega
  · exact A.single T (le_of_not_gt hx)
  · have V := A.rev.single (trip_rev T) (le_of_not_gt hx)
    rw [Q_rev A,P_rev A,R_rev A] at V
    rw [← score_rev D R Q c a 2 (by decide)]
    exact V
  simp only [flat,show (3:ℕ) ≠ 0 by decide,show (3:ℕ) ≠ 1 by decide,show (3:ℕ) ≠ 2 by decide,
    if_false]
  split
  · next m => exact (A.solid T).2 (fun n => ((mixable_iff A).mp m).1 ((tint_zero A).mp n).1)
  exact (A.solid T).1

end OMA.TwoActive

namespace OMA.TwoActive
open Finset
-- The possible encodings for four leaves, in increasing order.
def marks : List ℕ := [0, 1, 2, 3, 4, 9, 10, 11, 12, 18, 19, 20, 27, 28, 36, 81, 82, 83, 84, 90, 91, 92, 99, 100, 108, 162, 163, 164, 171, 172, 180, 243, 244, 252, 324]
def indexMap : ℕ := 0x220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000210000000000207c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e00000000001d70000000001b6990000000000000000000000000000000000000000000000000000000000000000000000000000000180000000000175800000000155130000000124503c000000000000000000000000000000000000000000000000000000000000000000e00000000000d30000000000b2890000000081c61400000040c2040
def capacity : ℕ := 0x2082082082082082082082082082081b81c82072082071b71c71c820820924924924924924924924924728828a20a28a2072082082082082492492492492492492492491ca20a28828a2881c820820820820924924924924924924924924728828a20a28a20720820820924928a28a28a28a28a28a28a28a20b24b2c92cb2c91c824924824924a28a28a28a28a28a28a28a2872c82cb24b2cb24720924920924928a28a28a28a28a28a28a28a1cb20b2c92cb2c91c824924824924a28a28a28a28a28a28a28a2872c82cb24b2cb24824924920924928a28a28a28a28a28a28a28a1cb20b2c92cb2c91c824924824924a28a28a28a28a28a28a28a2872c82cb24b2cb24720924920924928a28a28a28a28a28a28a28a20b24b2c92cb2c91c824924824924a28a28a28a28a28a28a28a2882c92cb24b2cb24720924920924928a28a28a28a28a28a28a28a20b24b2c92cb2c91c824924824924a28a28a28a28a28a28a28a2872c82cb24b2cb24824924920924928a28a28a28a28a28a28a28a1cb20b2c92cb2c91c824924824924a28a28a28a28a28a28a28a2872c82cb24b2cb24720924920924928a28a28a28a28a28a28a28a1cb20b2c92cb2c920924924824924a28a28a28a28a28a28a28a2872c82cb24b2cb24824924920924928a28a28a28a28a28a28a28a1cb20b2c92cb2c91c824924824924a28a28a28a28a28a28a28a2872c82cb24b2cb2472092491b71c72071c71c72082071c71c71c72082082081c71c800149414828a28b2cb2cb2cb2cb2cb2cb2cb2c830930c28c30c28720928a1c82082482082082492482082082082092092482082080528d518828a28b2cb2cb2cb2cb2cb2cb2cb2c830930c28c30c28824a28a20a28a2cb2cb2cb2cb2cb2cb2cb2cb20c24c30a30c30a1c824a28720820924924924924924924924924828828a2092492024d458720a28a2cb2cb2cb2cb2cb2cb2cb2cb1cc20c30930c30a20928a28828a28b2cb2cb2cb2cb2cb2cb2cb2c730830c24c30c28824a28a20a28a2cb2cb2cb2cb2cb2cb2cb2cb1cc20c30930c30a1c824a28720820924924924924924924924924828828a20a28a2041462081b71c71c71c81c71c71c81c72081c70070581c26081c4208208147208208208248208208248209248201602a480d92481482082061c82082492492492492492492492490990da24468a2462082081c720820924924924924924924924924428528a18a28a2082082081c820824924924924924924924924914a18a28728a2881461c820

-- Six-bit fields. Each entry is 32 plus a lower bound for the combined rate.
def address (m : ℕ) := Nat.land (Nat.shiftRight indexMap (Nat.mul 6 m)) 63
def credits (m n : ℕ) := Nat.land (Nat.shiftRight capacity
  (Nat.mul 6 (Nat.add (Nat.mul 35 (address m)) (address n)))) 63
def price (m n : ℕ) : ℤ := credits m n - (32 : ℤ)
def okCharge (m z : ℕ) := z = 0 ∨ limited m z
instance (m z) : Decidable (okCharge m z) := by unfold okCharge; infer_instance

set_option maxHeartbeats 60000000 in
theorem charges : marks.all (fun m => marks.all (fun n =>
    (List.range 4).all fun z => !decide (okCharge m z) || (List.range 4).all fun w =>
      decide (okCharge n w → price m n ≤ rate m z w + rate n w z))) = true := by decide +kernel

lemma four_marks : ∀ i < 4, ∀ j < 4, ∀ k < 4, ∀ l < 4, code4 i j k l ∈ marks := by
  decide +kernel

variable {α : Type*} [DecidableEq α]
variable {D : Finset (Finset α)} {R Q S : Finset α} {c a i : α}

lemma Place.in_marks (A : Place D R Q c a) : tint D c a Q ∈ marks := by
  obtain ⟨b,W⟩ := A.win
  have B (i) : typ b i < 4 := by unfold typ paint;split_ifs <;> decide
  rw [W.tints]
  exact four_marks _ (B 2) _ (B 3) _ (B 4) _ (B 5)

def pairPay (D : Finset (Finset α)) (R : Finset α) (c a : α) (q : Finset α × Finset α) :=
  score D R q.1 c a (disc D R q.2 c a) + score D R q.2 c a (disc D R q.1 c a)

lemma Place.pair (A : Place D R Q c a) (B : Place D R S c a)
    (T : Trip D c a Q) (V : Trip D c a S) :
    price (tint D c a Q) (tint D c a S) ≤ pairPay D R c a (Q,S) := by
  have E := charges
  simp only [List.all_eq_true,List.mem_range,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_false_iff_not,decide_eq_true_eq] at E
  obtain ⟨A1,A2⟩ := A.chart T
  obtain ⟨B1,B2⟩ := B.chart V
  have J := (E _ A.in_marks _ B.in_marks _ (disc_lt D R Q c a)).resolve_left (not_not.mpr A1)
  exact (J _ (disc_lt D R S c a) B1).trans (add_le_add (A2 _ (disc_lt _ _ _ _ _))
    (B2 _ (disc_lt _ _ _ _ _)))

end OMA.TwoActive

namespace OMA.TwoActive
open Finset
abbrev Chip := ℕ × ℕ
abbrev Capacity := ℕ → ℕ → ℕ

def guarded (m n : ℕ) : ℕ := if mixable (m + n) then credits m n else 32
def pushChip (f : Capacity) (d : Chip) : Capacity := fun m n =>
  Nat.add (f (Nat.add m d.1) (Nat.add n d.2)) (f (Nat.add m d.2) (Nat.add n d.1))
def roll : List Chip → Capacity → ℕ
  | [], f => f 0 0
  | d :: l, f => roll l (pushChip f d)

def axes : List Chip := [(0,0),(0,1),(0,9),(0,81),(1,1),(1,9),(1,81),(9,9),(9,81),(81,81)]
def normChip (d : Chip) := (min d.1 d.2,max d.1 d.2)

lemma normChip_mem : ∀ i < 4, ∀ j < 4, normChip (tag i,tag j) ∈ axes := by decide +kernel
lemma push_norm (d : Chip) (f : Capacity) : pushChip f (normChip d) = pushChip f d := by
  funext m n
  rcases le_total d.1 d.2 with h|h
  · simp [pushChip,normChip,min_eq_left h,max_eq_right h]
  simp [pushChip,normChip,min_eq_right h,max_eq_left h,Nat.add_comm]

lemma roll_norm (l : List Chip) (f : Capacity) : roll (l.map normChip) f = roll l f := by
  induction l generalizing f with
  | nil => rfl
  | cons d l ih => simp only [List.map_cons,roll,push_norm,ih]

def goodAxis (x : Chip) := axes.all fun y => axes.all fun z => axes.all fun w =>
  Nat.ble 512 (roll [x,y,z,w] guarded)

set_option maxHeartbeats 60000000 in
theorem axis0 : goodAxis (0, 0) = true := by decide +kernel
set_option maxHeartbeats 60000000 in
theorem axis1 : goodAxis (0, 1) = true := by decide +kernel
set_option maxHeartbeats 60000000 in
theorem axis2 : goodAxis (0, 9) = true := by decide +kernel
set_option maxHeartbeats 60000000 in
theorem axis3 : goodAxis (0, 81) = true := by decide +kernel
set_option maxHeartbeats 60000000 in
theorem axis4 : goodAxis (1, 1) = true := by decide +kernel
set_option maxHeartbeats 60000000 in
theorem axis5 : goodAxis (1, 9) = true := by decide +kernel
set_option maxHeartbeats 60000000 in
theorem axis6 : goodAxis (1, 81) = true := by decide +kernel
set_option maxHeartbeats 60000000 in
theorem axis7 : goodAxis (9, 9) = true := by decide +kernel
set_option maxHeartbeats 60000000 in
theorem axis8 : goodAxis (9, 81) = true := by decide +kernel
set_option maxHeartbeats 60000000 in
theorem axis9 : goodAxis (81, 81) = true := by decide +kernel

theorem all_axes : axes.all goodAxis = true := by
  simp only [axes,List.all_cons,List.all_nil,axis0,axis1,axis2,axis3,axis4,axis5,axis6,axis7,axis8,axis9]
  rfl

lemma roll_floor (l : List Chip) (h : l.length = 4) (m : ∀ i ∈ l, normChip i ∈ axes) :
    512 ≤ roll l guarded := by
  rw [← roll_norm]
  have g : (l.map normChip).length = 4 := by simpa
  have E : ∀ i ∈ l.map normChip, i ∈ axes := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact m _ hj
  generalize l.map normChip = t at *
  obtain ⟨x,y,z,w,rfl⟩ : ∃ x y z w, t = [x,y,z,w] := by
    match t with
    | [a,b,c,d] => exact ⟨a,b,c,d,rfl⟩
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at g
  have V := all_axes
  simp only [goodAxis,List.all_eq_true,ble_iff] at V
  exact V x (E x (by simp)) y (E y (by simp)) z (E z (by simp)) w (E w (by simp))
end OMA.TwoActive

namespace OMA.TwoActive
open Finset
variable {α : Type*} [DecidableEq α]

structure Arena (D : Finset (Finset α)) (R : Finset α) (c a : α) (U : Finset α)
    (ι : α → α) : Prop where
  fam : Fam D R
  ca : c ≠ a
  live : ∀ i ∈ U, {i} ∈ D
  inv : ∀ i ∈ U \ (core2 c a), ι i ∈ U \ (core2 c a) ∧ ι (ι i) = i

def space [Fintype α] (c a : α) (U : Finset α) (ι : α → α) :=
  (((univ : Finset α).powersetCard 6) ×ˢ ((univ : Finset α).powersetCard 6)).filter
    (fun q : Finset α × Finset α => q.1 ∩ q.2 = (core2 c a) ∧ q.1 ∪ q.2 = U ∧
      ∀ i ∈ U \ (core2 c a), (i ∈ q.1 ↔ ι i ∉ q.1))

lemma permute_sum {β : Type*} {A : Finset β} (τ : β → β) (h : ∀ q ∈ A, τ q ∈ A)
    (ht : ∀ q, τ (τ q) = q) (f : β → ℤ) :
    ∑ q ∈ A, f (τ q) = ∑ q ∈ A, f q :=
  sum_nbij' τ τ h h (fun q _ => ht q) (fun q _ => ht q) (fun _ _ => rfl)

variable {D : Finset (Finset α)} {R U : Finset α} {c a : α} {ι : α → α}
variable {q r : Finset α × Finset α}

lemma Hf.subset (h : Hf (core2 c a) U ι q) : q.1 ⊆ U := by
  rw [← h.2.2.2.1]
  exact subset_union_left
lemma Hf.here (h : Hf (core2 c a) U ι q) : leaves c a q.1 ⊆ leaves c a U := by
  intro i hi
  exact mem_sdiff.mpr ⟨h.subset (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩
lemma Hf.hereR (h : Hf (core2 c a) U ι q) {i : α} (hi : i ∈ leaves c a U) :
    i ∈ leaves c a q.2 ↔ i ∉ q.1 := by
  rw [leaves,mem_sdiff,h.not2 hi,and_iff_left (mem_sdiff.mp hi).2]
lemma Hf.hereL (_h : Hf (core2 c a) U ι q) {i : α} (hi : i ∈ leaves c a U) :
    i ∈ leaves c a q.1 ↔ i ∈ q.1 := by
  rw [leaves,mem_sdiff,and_iff_left (mem_sdiff.mp hi).2]
lemma Hf.common2 (h : Hf (core2 c a) U ι q) : core2 c a ⊆ q.1 := by
  rw [← h.2.2.1]
  exact inter_subset_left

lemma Hf.flip_eq (h : Hf (core2 c a) U ι q) {i : α} (hi : i ∈ leaves c a q.1) :
    (tf i (ι i) q).1 = insert (ι i) (q.1.erase i) := by
  have H := (mem_sdiff.mp hi).1
  have E := (h.2.2.2.2 i (h.here hi)).mp H
  rw [tf,fl,Equiv.swap_comm]
  exact fl_eq H E

lemma Hf.full_flip (h : Hf (core2 c a) U ι q) {i : α} (hi : i ∈ leaves c a q.1)
    {T : Finset α} (ht : T ⊆ (tf i (ι i) q).1) :
    i ∉ q.1 ∩ T ∧ T.card ≤ (q.1 ∩ T).card + 1 := by
  have H := (mem_sdiff.mp hi).1
  have E := (h.2.2.2.2 i (h.here hi)).mp H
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

lemma Arena.place (A : Arena D R c a U ι) (h : Hf (core2 c a) U ι q) : Place D R q.1 c a :=
  ⟨⟨A.fam,A.ca⟩,h.1,h.common2,fun i hi => A.live i (h.subset hi)⟩

lemma Hf.tr (h : Hf (core2 c a) U ι q) (T : Trip D c a U) : Trip D c a q.1 :=
  fun i hi => T i (h.here hi)
lemma Hf.hub (h : Hf (core2 c a) U ι q) (T : Hub D c a U) : Hub D c a q.1 :=
  fun i hi => T i (h.here hi)

variable [Fintype α]

lemma in_space : q ∈ space c a U ι ↔ Hf (core2 c a) U ι q := by
  simp [space,Hf,mem_powersetCard,and_assoc]

lemma Arena.flip (G : Arena D R c a U ι) (h : q ∈ space c a U ι) {i : α}
    (hi : i ∈ U \ (core2 c a)) : tf i (ι i) q ∈ space c a U ι :=
  in_space.mpr ((in_space.mp h).flip G.inv hi)
lemma Arena.swap (G : Arena D R c a U ι) (h : q ∈ space c a U ι) : q.swap ∈ space c a U ι :=
  in_space.mpr ((in_space.mp h).swap G.inv)

omit [Fintype α] in
lemma mirrored (i j : α) : tf i j q = tf j i q := by
  simp only [tf,fl,Equiv.swap_comm i j]
omit [Fintype α] in
lemma pairPay_swap (D : Finset (Finset α)) (R : Finset α) (c a : α) (q : Finset α × Finset α) :
    pairPay D R c a q.swap = pairPay D R c a q := add_comm _ _
omit [Fintype α] in
lemma pairPay_rev (D : Finset (Finset α)) (R : Finset α) (c a : α) (q : Finset α × Finset α) :
    pairPay D R a c q = pairPay D R c a q := by
  rw [pairPay,pairPay,disc_rev D R _ c a,disc_rev D R _ c a,score_rev _ _ _ _ _ _ (disc_lt _ _ _ _ _),
    score_rev _ _ _ _ _ _ (disc_lt _ _ _ _ _)]
end OMA.TwoActive

namespace OMA.TwoActive
open Finset
variable {α : Type*} [DecidableEq α]
variable {D : Finset (Finset α)} {R U L : Finset α} {c a i j : α} {ι : α → α}
variable {q r s : Finset α × Finset α}

def pick (ι : α → α) (q : Finset α × Finset α) (i : α) : α := if i ∈ q.1 then i else ι i
def side (w : α → ℕ) (ι : α → α) (L : Finset α) (q : Finset α × Finset α) :=
  ∑ i ∈ L, w (pick ι q i)
def pigment (D : Finset (Finset α)) (c a i : α) := tag (col D c a i)
lemma Hf.mate (h : Hf (core2 c a) U ι r) (hi : i ∈ leaves c a r.1) : ι i ∉ r.1 :=
  (h.2.2.2.2 i (h.here hi)).mp (mem_sdiff.mp hi).1

lemma Arena.side_eq (A : Arena D R c a U ι) (h : Hf (core2 c a) U ι r)
    (g : Hf (core2 c a) U ι q) :
    side (pigment D c a) ι (leaves c a r.1) q = tint D c a q.1 := by
  refine sum_bij (fun i _ => pick ι q i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    have I := h.here hi
    by_cases v : i ∈ q.1
    · rw [pick,if_pos v];exact (g.hereL I).mpr v
    rw [pick,if_neg v]
    exact (g.hereL (A.inv i I).1).mpr (by have := g.2.2.2.2 i I;tauto)
  · intro i hi j hj e
    have E := h.mate hi
    have F := h.mate hj
    have I := (A.inv _ (h.here hi)).2
    have J := (A.inv _ (h.here hj)).2
    have := (mem_sdiff.mp hi).1
    have := (mem_sdiff.mp hj).1
    unfold pick at e
    split_ifs at e <;> grind
  · intro i hi
    have I := g.here hi
    have K := (mem_sdiff.mp hi).1
    by_cases u : i ∈ r.1
    · exact ⟨i,(h.hereL I).mpr u,by simp [pick,K]⟩
    exact ⟨ι i,(h.hereL (A.inv _ I).1).mpr (by have := h.2.2.2.2 i I;tauto),
      by simp [pick,g.mate hi,(A.inv _ I).2]⟩

lemma Hf.split (h : Hf (core2 c a) U ι q) {i : α} (hi : i ∈ leaves c a U) :
    i ∈ leaves c a q.1 ∨ i ∈ leaves c a q.2 :=
  by rw [h.hereL hi,h.hereR hi];exact em _
lemma Arena.globalHub (A : Arena D R c a U ι) (h : Hf (core2 c a) U ι q)
    (x : ¬Hub D c a U) (y : ¬Hub D a c U) :
    mixable (tint D c a q.1 + tint D c a q.2) := by
  have K : ¬ (Hub D c a q.1 ∧ Hub D c a q.2) := by
    rintro ⟨k,l⟩
    exact x (fun i hi => (h.split hi).elim (k i) (l i))
  have J : ¬ (Hub D a c q.1 ∧ Hub D a c q.2) := by
    rintro ⟨k,l⟩
    simp only [Hub,leaves_rev c a] at k l y
    exact y (fun i hi => (h.split hi).elim (k i) (l i))
  have L := A.place h
  have M : Place D R q.2 c a := A.place (h.swap A.inv)
  rw [hub_test L,hub_test M] at K
  rw [hub_test_rev L,hub_test_rev M] at J
  have U1 := t_bounds L
  have U2 := t_bounds M
  unfold mixable
  generalize tint D c a q.1 = p at *
  generalize tint D c a q.2 = t at *
  unfold P Qn Rn at *
  omega

lemma Hf.other (h : Hf (core2 c a) U ι r) (hi : i ∈ leaves c a r.1)
    (hj : j ∈ leaves c a r.1) (_hn : j ≠ i) : j ≠ ι i :=
  fun e => h.mate hi (e ▸ (mem_sdiff.mp hj).1)
lemma side_shift (w : α → ℕ) (h : Hf (core2 c a) U ι r) (hi : i ∈ leaves c a r.1)
    (sub : L ⊆ leaves c a r.1) (n : i ∉ L) (q : Finset α × Finset α) :
    side w ι L (tf i (ι i) q) = side w ι L q := by
  refine sum_congr rfl fun j hj => ?_
  have N : j ≠ i := fun e => n (e ▸ hj)
  simp only [pick,tf,mem_fl_ne N (h.other hi (sub hj) N)]

end OMA.TwoActive

namespace OMA.TwoActive
open Finset
variable {α : Type*} [DecidableEq α]
variable {D : Finset (Finset α)} {R U L : Finset α} {c a i j : α} {ι : α → α}
variable {q r s : Finset α × Finset α}
variable [Fintype α]

def weight (w : α → ℕ) (ι : α → α) (L : Finset α) (f : Capacity) (q : Finset α × Finset α) : ℤ :=
  f (side w ι L q) (side w ι L q.swap)
def token (w : α → ℕ) (ι : α → α) (i : α) : Chip := (w i,w (ι i))
lemma Arena.shift (A : Arena D R c a U ι) (h : Hf (core2 c a) U ι r)
    (hi : i ∈ leaves c a r.1) (sub : L ⊆ leaves c a r.1) (n : i ∉ L)
    (w : α → ℕ) (f : Capacity) :
    2 * (∑ q ∈ space c a U ι, weight w ι (insert i L) f q) =
      ∑ q ∈ space c a U ι, weight w ι L (pushChip f (token w ι i)) q := by
  let F := weight w ι (insert i L) f
  have E := permute_sum (A := space c a U ι) (tf i (ι i))
    (fun _ hq => A.flip hq (h.here hi)) (tf_tf i (ι i)) F
  rw [two_mul]
  conv_lhs =>
    rhs
    rw [← E]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun q hq => ?_
  have g := in_space.mp hq
  have M (t : Finset α × Finset α) :
      side w ι (insert i L) t = side w ι L t + w (pick ι t i) := by
    rw [side,sum_insert n,add_comm]
    rfl
  have Y : (tf i (ι i) q).swap = tf i (ι i) q.swap := rfl
  have H := h.here hi
  simp only [F,weight,M,Y,side_shift w h hi sub n]
  simp only [pushChip,token,pick,tf,Prod.fst_swap,
    mem_fl_left,g.not2 H,g.not2 (A.inv i H).1]
  by_cases B : i ∈ q.1
  · have K := (g.2.2.2.2 i H).mp B
    simp [B,K]
  have K : ι i ∈ q.1 := by have := g.2.2.2.2 i H;tauto
  simp [B,K,add_comm]

lemma Arena.scale (A : Arena D R c a U ι) (h : Hf (core2 c a) U ι r)
    (w : α → ℕ) (l : List α) (nd : l.Nodup) (sub : l.toFinset ⊆ leaves c a r.1)
    (f : Capacity) :
    (2:ℤ)^l.length * (∑ q ∈ space c a U ι, weight w ι l.toFinset f q) =
      (space c a U ι).card * (roll (l.map (token w ι)) f : ℤ) := by
  induction l generalizing f with
  | nil => simp [weight,side,roll]
  | cons i l ih =>
    rw [List.toFinset_cons] at sub
    obtain ⟨hi,hl⟩ := insert_subset_iff.mp sub
    obtain ⟨n,d⟩ := List.nodup_cons.mp nd
    rw [List.length_cons,pow_succ,mul_assoc,List.toFinset_cons,A.shift h hi hl (by simpa using n),
      List.map_cons,roll,ih d hl]

lemma Arena.noHub (A : Arena D R c a U ι) (h : Hf (core2 c a) U ι r)
    (T : Trip D c a U) (x : ¬Hub D c a U) (y : ¬Hub D a c U) :
    0 ≤ ∑ q ∈ space c a U ι, pairPay D R c a q := by
  let L := leaves c a r.1
  let w := pigment D c a
  have E := A.scale h w L.toList L.nodup_toList (by simp [L]) guarded
  have H : L.card = 4 := (A.place h).four
  rw [length_toList,H,toList_toFinset] at E
  have J : 512 ≤ roll (L.toList.map (token w ι)) guarded := by
    apply roll_floor _ (by simp [H])
    intro j hj
    obtain ⟨i,-,rfl⟩ := List.mem_map.mp hj
    exact normChip_mem _ (col_lt D c a i) _ (col_lt D c a (ι i))
  have C : (space c a U ι).card * (512 : ℤ) ≤
      (space c a U ι).card * (roll (L.toList.map (token w ι)) guarded : ℤ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast J) (by positivity)
  have B : (∑ q ∈ space c a U ι, weight w ι L guarded q) ≤
      ∑ q ∈ space c a U ι, (pairPay D R c a q + 32) := by
    refine sum_le_sum fun q hq => ?_
    have g := in_space.mp hq
    have V : Hf (core2 c a) U ι q.swap := g.swap A.inv
    have G := (A.place g).pair (A.place V) (g.tr T) (V.tr T)
    unfold weight
    rw [A.side_eq h g,A.side_eq h V]
    change (guarded (tint D c a q.1) (tint D c a q.2) : ℤ) ≤ _
    rw [guarded,if_pos (A.globalHub g x y)]
    change price (tint D c a q.1) (tint D c a q.2) ≤ pairPay D R c a q at G
    unfold price at G
    omega
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at B
  norm_num at E
  omega
end OMA.TwoActive

namespace OMA.TwoActive
open Finset
variable {α : Type*} [DecidableEq α]
variable {D : Finset (Finset α)} {R U L : Finset α} {c a i j : α} {ι : α → α}
variable {q r s : Finset α × Finset α}

lemma Place.only (A : Place D R L c a) (T : Trip D c a L) (H : Hub D c a L) :
    (disc D R L c a = 0 ∧ 0 ≤ score D R L c a 0) ∨
    (disc D R L c a = 1 ∧ 2 ≤ P (tint D c a L) ∧
      4 - 4 * (P (tint D c a L) : ℤ) ≤ score D R L c a 0 ∧ 12 ≤ score D R L c a 1) := by
  rcases A.dichotomy T with ⟨z,g,-⟩|⟨-,-,-,-,-,-,z,g⟩
  · exact Or.inl ⟨z,g⟩
  obtain ⟨e,f⟩ := (hub_test A).mp H
  unfold limited at z
  have K : disc D R L c a = 1 := by omega
  right
  refine ⟨K,by omega,?_,?_⟩
  · simpa [starPay,K,e] using g 0 (by decide)
  simpa [starPay,K] using g 1 (by decide)

def owe (D : Finset (Finset α)) (c a : α) (q : Finset α × Finset α) :=
  2 ≤ (colorSet D c a q.1 1).card ∧ (colorSet D c a q.2 1).card = 0 ∧ largeAt D q.2 c

lemma Arena.debt (A : Arena D R c a U ι) (T : Trip D c a U) (H : Hub D c a U)
    (h : Hf (core2 c a) U ι q) (e : pairPay D R c a q < 0) :
    (owe D c a q ∧ 4 - 4 * ((colorSet D c a q.1 1).card : ℤ) ≤ pairPay D R c a q) ∨
    (owe D c a q.swap ∧ 4 - 4 * ((colorSet D c a q.2 1).card : ℤ) ≤ pairPay D R c a q) := by
  have g : Hf (core2 c a) U ι q.swap := h.swap A.inv
  have X := (A.place h).only (h.tr T) (h.hub H)
  have Y := (A.place g).only (g.tr T) (g.hub H)
  have D2 : Place D R q.2 c a := A.place g
  have X' := ((A.place h).pure (h.tr T) (h.hub H)).2
  have Y' := ((A.place g).pure (g.tr T) (g.hub H)).2
  have K := (t_bounds (A.place h)).1
  have J := (t_bounds (A.place g)).1
  simp only [pairPay,owe,Prod.fst_swap,Prod.snd_swap,(counts (A.place h)).1,
    (counts D2).1] at *
  rcases X with ⟨z,x⟩|⟨z,p,x,x'⟩ <;> rcases Y with ⟨w,y⟩|⟨w,s,y,y'⟩ <;>
    rw [z,w] at e ⊢
  · omega
  · rcases X' with v|⟨v,u,d⟩
    · omega
    right
    refine ⟨⟨?_,?_,u⟩,?_⟩ <;> omega
  · rcases Y' with v|⟨v,u,d⟩
    · omega
    left
    refine ⟨⟨?_,?_,u⟩,?_⟩ <;> omega
  omega

lemma Arena.sumC (A : Arena D R c a U ι) (h : Hf (core2 c a) U ι q) (k) :
    (colorSet D c a q.1 k).card + (colorSet D c a q.2 k).card = (colorSet D c a U k).card := by
  have g : Hf (core2 c a) U ι q.swap := h.swap A.inv
  have J : colorSet D c a q.1 k ∪ colorSet D c a q.2 k = colorSet D c a U k := by
    ext i
    simp only [mem_union,color_mem]
    exact ⟨fun e => e.elim (fun v => ⟨h.here v.1,v.2⟩) (fun v => ⟨g.here v.1,v.2⟩),
      fun e => (h.split e.1).imp (fun v => ⟨v,e.2⟩) (fun v => ⟨v,e.2⟩)⟩
  have N : Disjoint (colorSet D c a q.1 k) (colorSet D c a q.2 k) := by
    rw [disjoint_left]
    intro i hi hj
    have e := (color_mem.mp hi).1
    exact (h.hereR (h.here e)).mp (color_mem.mp hj).1 ((mem_sdiff.mp e).1)
  exact (card_union_of_disjoint N).symm.trans (congrArg Finset.card J)

lemma Arena.after (A : Arena D R c a U ι) (h : Hf (core2 c a) U ι q) {i}
    (hi : i ∈ colorSet D c a U 1) (E : owe D c a q) :
    colorSet D c a (tf i (ι i) q).2 1 = {i} := by
  obtain ⟨-,n,-⟩ := E
  have N : colorSet D c a q.2 1 = ∅ := card_eq_zero.mp n
  have K := (color_mem.mp hi).1
  have C := (color_mem.mp hi).2
  have I : i ∈ q.1 := by
    by_contra v
    exact (notMem_empty i) (N ▸ (color_mem.mpr ⟨(h.hereR K).mpr v,C⟩ : i ∈ colorSet D c a q.2 1))
  have J : ι i ∈ q.2 := (h.not2 (A.inv i K).1).mpr ((h.2.2.2.2 _ K).mp I)
  have g : Hf (core2 c a) U ι q.swap := h.swap A.inv
  have B : (tf i (ι i) q).2 = insert i (q.2.erase (ι i)) := fl_eq J
    (fun e => (h.not2 K).mp e I)
  ext j
  rw [mem_singleton,color_mem,B,leaves,mem_sdiff,mem_insert]
  constructor
  · rintro ⟨⟨h1,h2⟩,h3⟩
    rcases h1 with e|e
    · exact e
    have R : j ∈ colorSet D c a q.2 1 :=
      color_mem.mpr ⟨mem_sdiff.mpr ⟨(mem_erase.mp e).2,h2⟩,h3⟩
    rw [N] at R;simp at R
  rintro rfl
  exact ⟨⟨Or.inl rfl,(mem_sdiff.mp K).2⟩,C⟩

end OMA.TwoActive

namespace OMA.TwoActive
open Finset
variable {α : Type*} [DecidableEq α]
variable {D : Finset (Finset α)} {R U L : Finset α} {c a i j : α} {ι : α → α}
variable {q r s : Finset α × Finset α}

lemma Arena.surplus (A : Arena D R c a U ι) (T : Trip D c a U) (H : Hub D c a U)
    (h : Hf (core2 c a) U ι q) {i} (hi : i ∈ colorSet D c a U 1)
    (E : owe D c a q) :
    4 ≤ pairPay D R c a (tf i (ι i) q) := by
  let r := tf i (ι i) q
  have K := (color_mem.mp hi).1
  have g : Hf (core2 c a) U ι r := h.flip A.inv K
  have f : Hf (core2 c a) U ι r.swap := g.swap A.inv
  have P2 : Place D R r.2 c a := A.place f
  have B : colorSet D c a r.2 1 = {i} := A.after h hi E
  have Z : P (tint D c a r.2) = 1 := by rw [(counts P2).1,B,card_singleton]
  have C : P (tint D c a r.1) ≤ 3 := by
    have X : (colorSet D c a U 1).card ≤ 4 := by
      rw [← A.sumC h,E.2.1,← (counts (A.place h)).1,add_zero]
      exact (t_bounds (A.place h)).1
    rw [← A.sumC g,B,card_singleton] at X
    rw [(counts (A.place g)).1];omega
  have n : ¬ (r.2 ∈ D ∧ smallAt D r.2 c) := by
    rintro ⟨hr,v⟩
    obtain ⟨W,hw,hs,hc,h4⟩ := E.2.2
    have hi' : i ∈ leaves c a r.swap.1 := (color_mem.mp
      (show i ∈ colorSet D c a r.2 1 from B.symm ▸ mem_singleton_self _)).1
    have J : W ⊆ (tf i (ι i) r.swap).1 := by
      change W ⊆ (tf i (ι i) (tf i (ι i) q)).2
      rwa [tf_tf]
    have L := (f.full_flip hi' J).2
    change W.card ≤ (r.2 ∩ W).card + 1 at L
    have U := v _ (A.fam.cl _ hr _ hw) inter_subset_left fun x => hc (mem_inter.mp x).2
    omega
  have M := P2.pure (f.tr T) (f.hub H)
  have V := P2.only (f.tr T) (f.hub H)
  have V0 : disc D R r.2 c a = 0 := by omega
  have V1 : 4 ≤ score D R r.2 c a 0 := le_of_not_gt (fun e => n (M.1 Z e))
  have V2 : 12 ≤ score D R r.2 c a 1 := by rcases M.2 with m|⟨m,-⟩ <;> omega
  change 4 ≤ pairPay D R c a r
  rw [pairPay,V0]
  rcases (A.place g).only (g.tr T) (g.hub H) with ⟨v,j⟩|⟨v,p,j,-⟩ <;> rw [v] <;> omega

lemma Arena.recv (A : Arena D R c a U ι) (T : Trip D c a U) (H : Hub D c a U)
    (h : Hf (core2 c a) U ι q) {i} (hi : i ∈ colorSet D c a U 1)
    (e : pairPay D R c a (tf i (ι i) q) < 0) :
    4 ≤ pairPay D R c a q ∧ (colorSet D c a q.1 1 = {i} ∨ colorSet D c a q.2 1 = {i}) := by
  have g := h.flip A.inv (color_mem.mp hi).1
  rcases A.debt T H g e with ⟨k,-⟩|⟨k,-⟩
  · have x := A.surplus T H g hi k
    have y := A.after g hi k
    rw [tf_tf] at x y
    exact ⟨x,Or.inr y⟩
  have u : Hf (core2 c a) U ι (tf i (ι i) q).swap := g.swap A.inv
  have x := A.surplus T H u hi k
  have y := A.after u hi k
  have J : tf i (ι i) (tf i (ι i) q).swap = q.swap := by
    change tf i (ι i) (tf i (ι i) q.swap) = _
    rw [tf_tf]
  rw [J] at x y
  have Z : pairPay D R c a q.swap = pairPay D R c a q := add_comm _ _
  rw [Z] at x
  exact ⟨x,Or.inl y⟩
open scoped Classical

noncomputable def flag (P : Prop) : ℤ := if P then 1 else 0
lemma flag_nn (P) : 0 ≤ flag P := by unfold flag; split <;> decide
lemma flag_le (P) : flag P ≤ 1 := by unfold flag; split <;> decide
lemma flag_on {P} (h : P) : flag P = 1 := if_pos h
lemma flag_off {P} (h : ¬ P) : flag P = 0 := if_neg h
lemma sum_flag {β : Type*} (Z : Finset β) (P : β → Prop) :
    ∑ x ∈ Z, flag (P x) = ((Z.filter P).card : ℤ) := by
  have E : ((Z.filter P).card : ℤ) = ∑ _ ∈ Z.filter P, (1:ℤ) := by simp
  rw [E,sum_filter]; rfl

end OMA.TwoActive

namespace OMA.TwoActive
open Finset
variable {α : Type*} [DecidableEq α]
variable {D : Finset (Finset α)} {R U L : Finset α} {c a i j : α} {ι : α → α}
variable {q r s : Finset α × Finset α}
open scoped Classical

def share (p : ℕ) : ℤ := if p = 2 then 2 else 4

lemma Arena.freeLunch (A : Arena D R c a U ι) (T : Trip D c a U) (H : Hub D c a U)
    (h : Hf (core2 c a) U ι q) (e : pairPay D R c a q < 0) :
    0 ≤ pairPay D R c a q + share (colorSet D c a U 1).card * (colorSet D c a U 1).card := by
  have E := A.sumC h 1
  unfold share
  rcases A.debt T H h e with ⟨⟨x,y,-⟩,v⟩|⟨⟨x,y,-⟩,v⟩ <;>
    try simp only [Prod.fst_swap,Prod.snd_swap] at *
  all_goals split <;> omega

omit [DecidableEq α] in
lemma limited_in (S X Y : Finset α) (h : ∀ i ∈ S, X = {i} ∨ Y = {i})
    (n : X.card + Y.card ≠ 2) : S.card ≤ 1 := by
  rw [card_le_one]
  intro i hi j hj
  rcases h i hi with x|x <;> rcases h j hj with y|y
  · exact singleton_inj.mp (x.symm.trans y)
  · exfalso;apply n;rw [x,y,card_singleton,card_singleton]
  · exfalso;apply n;rw [x,y,card_singleton,card_singleton]
  exact singleton_inj.mp (x.symm.trans y)

omit [DecidableEq α] in
lemma cmem (X : Finset α) (p : α → Prop) (i) :
    i ∈ @Finset.filter α p (fun _ => Classical.propDecidable _) X ↔ i ∈ X ∧ p i := mem_filter

lemma Arena.localTax (A : Arena D R c a U ι) (T : Trip D c a U) (H : Hub D c a U)
    (h : Hf (core2 c a) U ι q) :
    let V := colorSet D c a U 1
    let pay := pairPay D R c a
    share V.card * (∑ i ∈ V, flag (pay (tf i (ι i) q) < 0)) ≤
      pay q + share V.card * (V.card * flag (pay q < 0)) := by
  intro V pay
  let S := @Finset.filter α (fun i => pay (tf i (ι i) q) < 0) (fun _ => Classical.propDecidable _) V
  rw [sum_flag]
  change share V.card * (S.card : ℤ) ≤ _
  by_cases E : S = ∅
  · rw [E,card_empty,Nat.cast_zero,mul_zero]
    by_cases v : pay q < 0
    · rw [flag_on v,mul_one]
      exact A.freeLunch T H h v
    rw [flag_off v,mul_zero,mul_zero,add_zero]
    omega
  have G (i) (hi : i ∈ S) :
      4 ≤ pay q ∧ (colorSet D c a q.1 1 = {i} ∨ colorSet D c a q.2 1 = {i}) :=
    A.recv T H h ((cmem V (fun i => pay (tf i (ι i) q) < 0) i).mp hi).1 ((cmem V (fun i => pay (tf i (ι i) q) < 0) i).mp hi).2
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr E
  have B := (G i hi).1
  rw [flag_off (by omega : ¬pay q < 0),mul_zero,mul_zero,add_zero,share]
  split
  · have K : S.card ≤ V.card := card_le_card (fun i hi => ((cmem V (fun j => pay (tf j (ι j) q) < 0) i).mp hi).1)
    omega
  next v =>
    have K := limited_in S _ _ (fun j hj => (G j hj).2) (by rwa [A.sumC h])
    omega

variable [Fintype α]

lemma Arena.hubPay (A : Arena D R c a U ι) (T : Trip D c a U) (H : Hub D c a U) :
    0 ≤ ∑ q ∈ space c a U ι, pairPay D R c a q := by
  let V := colorSet D c a U 1
  let S := space c a U ι
  let f := fun q => flag (pairPay D R c a q < 0)
  have E : (∑ q ∈ S, share V.card * (∑ i ∈ V, f (tf i (ι i) q))) ≤
      ∑ q ∈ S, (pairPay D R c a q + share V.card * (V.card * f q)) :=
    sum_le_sum fun q hq => A.localTax T H (in_space.mp hq)
  have K : (∑ q ∈ S, ∑ i ∈ V, f (tf i (ι i) q)) =
      ∑ q ∈ S, (V.card : ℤ) * f q := by
    rw [sum_comm]
    calc
      _ = ∑ _i ∈ V, ∑ q ∈ S, f q := sum_congr rfl fun i hi =>
        permute_sum _ (fun _ hq => A.flip hq (color_mem.mp hi).1) (tf_tf i (ι i)) f
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_sum]
  rw [← mul_sum,K,sum_add_distrib,mul_sum] at E
  unfold S at *
  omega

lemma Arena.hubPayRev (A : Arena D R c a U ι) (T : Trip D c a U) (H : Hub D a c U) :
    0 ≤ ∑ q ∈ space c a U ι, pairPay D R c a q := by
  have B : Arena D R a c U ι :=
    ⟨A.fam,A.ca.symm,A.live,by rw [core2,pair_comm];exact A.inv⟩
  have E := B.hubPay (trip_rev T) H
  have X : space a c U ι = space c a U ι := by rw [space,space,core2,pair_comm a c];rfl
  rw [X] at E
  simpa only [pairPay_rev D R c a] using E
end OMA.TwoActive

namespace OMA.TwoActive
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]
variable {D : Finset (Finset α)} {R U : Finset α} {c a : α} {ι : α → α}
variable {q r : Finset α × Finset α}

lemma Arena.down (A : Arena D R c a U ι) (h : Hf (core2 c a) U ι q) {i}
    (hi : exposes D c a i q.1) : tiny D (tf i (ι i) q).1 := by
  intro T hd ht
  obtain ⟨hm,hk⟩ := h.full_flip hi.2.1 ht
  have K := hi.2.2 _ (A.fam.cl _ hi.1 _ hd) inter_subset_left hm
  omega

lemma Arena.injection (A : Arena D R c a U ι) (h : Hf (core2 c a) U ι q) (g : Hf (core2 c a) U ι r)
    {i j} (hi : exposes D c a i q.1) (hj : exposes D c a j r.1)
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
    · have M := (mem_sdiff.mp hi.2.1).1
      exact (h.2.2.2.2 _ (h.here hi.2.1)).mp M (f ▸ M)
    exact (mem_erase.mp f).1 rfl
  have K : (q.1 ∩ r.1).card ≤ 3 := by
    have x := hi.2.2 _ (A.fam.cl _ hi.1 _ hj.1) inter_subset_left fun k => Ni (mem_inter.mp k).2
    omega
  have L : (q.1.erase i).erase (ι j) ⊆ q.1 ∩ r.1 := by
    intro x hx
    obtain ⟨xn,xq⟩ := mem_erase.mp hx
    have M : x ∈ insert (ι i) (q.1.erase i) := mem_insert_of_mem xq
    rw [E] at M
    exact mem_inter.mpr ⟨(mem_erase.mp xq).2,
      (mem_erase.mp ((mem_insert.mp M).resolve_left xn)).2⟩
  have B := (card_le_card L).trans K
  have C : (q.1.erase i).card = 5 := by rw [card_erase_of_mem (mem_sdiff.mp hi.2.1).1,h.1]
  by_cases H : ι j ∈ q.1.erase i
  · rw [card_erase_of_mem H,C] at B; omega
  · rw [erase_eq_of_notMem H,C] at B; omega

variable [Fintype α]
lemma Arena.flow (A : Arena D R c a U ι) :
    (∑ q ∈ space c a U ι, flag (bare D c a q.1)) ≤
      ∑ q ∈ space c a U ι, flag (tiny D q.1) := by
  rw [sum_flag (space c a U ι) (fun q => bare D c a q.1),sum_flag (space c a U ι) (fun q => tiny D q.1)]
  let X := (space c a U ι).filter (fun q => bare D c a q.1)
  have pick : ∀ q ∈ X, ∃ i, exposes D c a i q.1 := by
    intro q hq
    exact (mem_filter.mp hq).2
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
    exact mem_filter.mpr ⟨A.flip K (H.here (hi q hq).2.1),A.down H (hi q hq)⟩
  · intro q hq r hr e
    change q ∈ X at hq
    change r ∈ X at hr
    simp only [dif_pos hq,dif_pos hr] at e
    exact A.injection (in_space.mp (mem_filter.mp hq).1) (in_space.mp (mem_filter.mp hr).1)
      (hi q hq) (hi r hr) e

noncomputable def delta (D : Finset (Finset α)) (c a : α) (Q : Finset α) :=
  20 * (flag (bare D c a Q) - flag (tiny D Q))
noncomputable def payout (D : Finset (Finset α)) (R Q : Finset α) (c a : α) (z : ℕ) :=
  score D R Q c a z + delta D c a Q
noncomputable def amount2 (D : Finset (Finset α)) (R : Finset α) (c a : α)
    (q : Finset α × Finset α) :=
  payout D R q.1 c a (disc D R q.2 c a) + payout D R q.2 c a (disc D R q.1 c a)
omit [Fintype α] in
lemma amount2_swap (D : Finset (Finset α)) (R : Finset α) (c a : α) (q : Finset α × Finset α) :
    amount2 D R c a q.swap = amount2 D R c a q := add_comm _ _

lemma Arena.collect (A : Arena D R c a U ι) (h : 0 ≤ ∑ q ∈ space c a U ι, amount2 D R c a q) :
    0 ≤ ∑ q ∈ space c a U ι, pairPay D R c a q := by
  have E := A.flow
  have L : (∑ q ∈ space c a U ι, delta D c a q.1) ≤ 0 := by
    unfold delta
    rw [← mul_sum,sum_sub_distrib]
    omega
  have M : (∑ q ∈ space c a U ι, delta D c a q.2) ≤ 0 :=
    (permute_sum Prod.swap (fun _ => A.swap) (fun _ => rfl) (fun q => delta D c a q.1)).le.trans L
  simp only [pairPay,amount2,payout,sum_add_distrib] at *
  omega
end OMA.TwoActive

namespace OMA.TwoActive
open Finset
variable {α : Type*} [DecidableEq α]
variable {D : Finset (Finset α)} {R Q : Finset α} {c a i : α} {b : ℕ → Bool} {f : ℕ → α}

def regular (D : Finset (Finset α)) (R Q : Finset α) (c a : α) : Prop :=
  disc D R Q c a = 0 ∧ 0 ≤ payout D R Q c a 0 ∧ -11 ≤ payout D R Q c a 1 ∧
  -11 ≤ payout D R Q c a 2 ∧ -22 ≤ payout D R Q c a 3
def alone (D : Finset (Finset α)) (R Q : Finset α) (c a : α) : Prop :=
  core2 c a ∉ D ∧ disc D R Q c a ≤ 2 ∧ 16 ≤ payout D R Q c a 0 ∧
    0 ≤ payout D R Q c a 1 ∧ 0 ≤ payout D R Q c a 2
lemma delta_nn (D : Finset (Finset α)) (Q : Finset α) (c a : α) (h : ¬ tiny D Q) :
    0 ≤ delta D c a Q := by
  rw [delta,flag_off h]
  have := flag_nn (bare D c a Q)
  omega

lemma delta_low (D : Finset (Finset α)) (Q : Finset α) (c a : α) :
    -20 ≤ delta D c a Q := by
  have := flag_nn (bare D c a Q)
  have := flag_le (tiny D Q)
  unfold delta;omega

lemma Place.wall (A : Place D R Q c a) (h : tiny D Q) (z) (hz : z < 4) :
    (tinyFloor z : ℤ) - 32 ≤ payout D R Q c a z := by
  obtain ⟨b,W⟩ := A.win
  obtain ⟨f,H,-,-,E⟩ := W.enc
  have J : Contained b small9 := by
    intro t ht hb
    rw [E,W.live H] at hb
    rw [small9,ble_iff,← card_emb H ht]
    exact h _ hb (H.emb_sub _)
  have K := W.ready.testBound (checkTiny z hz) W.ready.init J
  have := delta_low D Q c a
  rw [payout,W.scores,vv]
  omega

lemma Place.sort (A : Place D R Q c a) :
    regular D R Q c a ∨ alone D R Q c a ∨ center D R Q c a := by
  by_cases n : xs D R Q < 0
  · rcases A.classes n with ⟨e,⟨d,k⟩,p⟩|c'
    · have h : ¬tiny D Q := by
        obtain ⟨i,H,-⟩ := e
        intro u
        have := u _ H (Subset.refl _)
        rw [A.size] at this;omega
      have g : delta D c a Q = 20 := by rw [delta,flag_on e,flag_off h];decide
      have b0 := p 0 (by decide)
      have b1 := (p 1 (by decide)).1
      have b2 := (p 2 (by decide)).1
      have b3 := (p 3 (by decide)).1
      by_cases v : disc D R Q c a = 0
      · left;unfold regular payout;rw [g];omega
      right;left
      exact ⟨mt k v,d,by rw [payout,g]; exact b0.2 rfl v,
        by rw [payout,g];exact b1,by rw [payout,g];exact b2⟩
    exact Or.inr (Or.inr c')
  left
  refine ⟨by simp [disc,zone,n],?_⟩
  by_cases x : tiny D Q
  · have K (z) (e : z < 4) := A.wall x z e
    have X := K 0 (by decide)
    have Y := K 1 (by decide)
    have Z := K 2 (by decide)
    have W := K 3 (by decide)
    norm_num [tinyFloor] at X Y Z W
    omega
  have G := delta_nn D Q c a x
  obtain ⟨b,W⟩ := A.win
  have U := W.ready.lower (by rw [W.val] at n;omega)
  simp only [payout,W.scores]
  omega

lemma Place.core_cases (A : Place D R Q c a) (h : core2 c a ∈ D) :
    regular D R Q c a ∨ center D R Q c a :=
  A.sort.imp_right fun e => e.resolve_left (fun k => k.1 h)
lemma Place.no_core (A : Place D R Q c a) (h : core2 c a ∉ D) :
    regular D R Q c a ∨ alone D R Q c a :=
  A.sort.imp_right fun e => e.resolve_right (fun k => h k.2.1)

lemma absent_pay {S} (A : Place D R Q c a) (B : Place D R S c a) (h : core2 c a ∉ D) :
    0 ≤ amount2 D R c a (Q,S) := by
  simp only [amount2]
  have E := A.no_core h
  have F := B.no_core h
  unfold regular alone at E F
  have k : disc D R Q c a ≤ 2 := by omega
  have l : disc D R S c a ≤ 2 := by omega
  interval_cases (disc D R Q c a) <;> interval_cases (disc D R S c a) <;> omega

lemma center.fields (h : center D R Q c a) :
    core2 c a ∈ D ∧ Trip D c a Q ∧ limited (tint D c a Q) (disc D R Q c a) :=
  ⟨h.2.1,h.2.2.1,h.2.2.2.2.2.2.1⟩
lemma center.big (h : center D R Q c a) (hi : i ∈ leaves c a Q) : largeAt D Q i :=
  h.2.2.2.1 i hi
lemma center.large (A : Place D R Q c a) (h : center D R Q c a) : ¬tiny D Q := by
  intro u
  have := u _ h.1 (Subset.refl _)
  rw [A.size] at this;omega
lemma center.floor (A : Place D R Q c a) (h : center D R Q c a) :
    (if disc D R Q c a = 3 then -4 else
      4 - 4 * ((P (tint D c a Q) + Qn (tint D c a Q) : ℕ) : ℤ)) ≤ payout D R Q c a 0 := by
  have v := h.fields.2.2
  have n : disc D R Q c a ≠ 0 := by unfold limited at v;omega
  have F := h.2.2.2.2.2.2.2 0 (by decide)
  have := delta_nn D Q c a (center.large A h)
  norm_num [starPay,Ne.symm n] at F
  rw [payout]
  split_ifs at * <;> omega

end OMA.TwoActive

namespace OMA.TwoActive
open Finset
variable {α : Type*} [DecidableEq α]
variable {D : Finset (Finset α)} {R Q : Finset α} {c a i : α} {b : ℕ → Bool} {f : ℕ → α}

def separate (D : Finset (Finset α)) (c a i : α) (Q : Finset α) :=
  ∀ T ∈ D, T ⊆ Q → c ∈ T → a ∈ T → i ∉ T
def shortOf (D : Finset (Finset α)) (c : α) (Q : Finset α) :=
  ∀ T ∈ D, T ⊆ Q → c ∉ T → T.card ≤ 3
def restT (D : Finset (Finset α)) (c a i : α) (Q : Finset α) :=
  ∀ j ∈ leaves c a Q, j ≠ i → member3 D c a j
def restC (D : Finset (Finset α)) (c a i : α) (Q : Finset α) :=
  ∀ j ∈ leaves c a Q, j ≠ i → ({c,j} : Finset α) ∈ D

lemma Window.isolated (W : Window D R c a Q b) (H : En Q f)
    (h0 : f 0 = c) (h1 : f 1 = a) (h2 : f 2 = i) (E : b = code D R Q f)
    (S : separate D c a i Q) : Contained b unshared := by
  intro t ht hb
  rw [E,W.live H] at hb
  rw [unshared,Bool.not_eq_true',← Bool.not_eq_true]
  simp only [both,Bool.and_eq_true,← H.mem_emb (by decide : 0 < 6),
    ← H.mem_emb (by decide : 1 < 6),← H.mem_emb (by decide : 2 < 6),h0,h1,h2]
  exact fun e => S _ hb (H.emb_sub _) e.1.1 e.1.2 e.2

lemma Window.short (W : Window D R c a Q b) (H : En Q f)
    (E : b = code D R Q f) {j} (hj : j < 6) (n : shortOf D (f j) Q) (t)
    (ht : t < 64) (hb : b t = true) : (bt t j || small9 t) = true := by
  rw [E,W.live H] at hb
  rw [Bool.or_eq_true,← H.mem_emb hj,small9,ble_iff,← card_emb H ht]
  exact or_iff_not_imp_left.mpr (n _ hb (H.emb_sub _))

lemma Window.remaining (W : Window D R c a Q b) (H : En Q f)
    (h0 : f 0 = c) (h1 : f 1 = a) (h2 : f 2 = i) (E : b = code D R Q f)
    (T : restT D c a i Q) (t) (ht : t < 64) (hb : triple t = true) (hn : bt t 2 = false) :
    b t = true := by
  have K : ∀ t < 64, triple t = true → bt t 2 = false →
      ∃ j < 6, 3 ≤ j ∧ t = 3+2^j := by decide +kernel
  obtain ⟨j,hj,h3,rfl⟩ := K t ht hb hn
  have M := H.leaf h0 h1 hj (by omega)
  rw [E,W.live H,emb_tri _ j hj (by omega),h0,h1]
  exact T _ M (fun e => by have := H.inj j hj 2 (by decide) (e.trans h2.symm);omega)

lemma Place.lone (A : Place D R Q c a) (hi : i ∈ leaves c a Q)
    (core : core2 c a ∈ D) (S : separate D c a i Q) (z) (hz : z < 4) :
    (sepFloor z : ℤ) ≤ payout D R Q c a z := by
  by_cases h : tiny D Q
  · have K := A.wall h z hz
    interval_cases z <;> norm_num [tinyFloor,sepFloor] at * <;> omega
  obtain ⟨b,f,W,H,e0,e1,e2,e⟩ := A.pin hi
  have K := W.ready.testBound (checkSep z hz) (W.begin core) (W.isolated H e0 e1 e2 e S)
  have := delta_nn D Q c a h
  have V : sepFloor z ≤ 12 := by unfold sepFloor;split <;> decide
  rw [payout,W.scores,vv]
  omega

lemma Place.firstPlus (A : Place D R Q c a) (hi : i ∈ leaves c a Q)
    (core : core2 c a ∈ D) (S : separate D c a i Q)
    (T : restT D c a i Q) (P : restC D c a i Q) (n : shortOf D c Q)
    (h : ¬tiny D Q) (z) (hz : z < 4) :
    (starFloor z : ℤ) - 12 ≤ payout D R Q c a z := by
  obtain ⟨b,f,W,H,e0,e1,e2,e⟩ := A.pin hi
  have B : Allows b firstS := by
    intro t ht hb
    simp only [firstS,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at hb
    rcases hb with g|⟨g|g,hg⟩
    · exact W.begin core t ht g
    · exact W.remaining H e0 e1 e2 e T t ht g hg
    apply W.first t ht g core H e0 e1 e
    intro j hj h2 he
    apply P _ (H.leaf e0 e1 hj h2)
    intro w
    have := H.inj j hj 2 (by decide) (w.trans e2.symm)
    subst j;subst t;contradiction
  have L : Contained b limitB := by
    intro t ht hb
    exact (Bool.and_eq_true _ _).mpr ⟨W.isolated H e0 e1 e2 e S t ht hb,
      W.short H e (by decide) (e0.symm ▸ n) _ ht hb⟩
  have F := W.ready.testBound (checkFirst z hz) B L
  have := delta_nn D Q c a h
  rw [payout,W.scores,vv];omega

lemma Place.secondPlus (A : Place D R Q c a) (hi : i ∈ leaves c a Q)
    (core : core2 c a ∈ D) (S : separate D c a i Q)
    (T : restT D c a i Q) (P : restC D a c i Q) (n : shortOf D a Q)
    (h : ¬tiny D Q) (z) (hz : z < 4) :
    (starFloor (mirror z) : ℤ) - 12 ≤ payout D R Q c a z := by
  obtain ⟨b,f,W,H,e0,e1,e2,e⟩ := A.pin hi
  have B : Allows b secondS := by
    intro t ht hb
    simp only [secondS,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at hb
    rcases hb with g|⟨g|g,hg⟩
    · exact W.begin core t ht g
    · exact W.remaining H e0 e1 e2 e T t ht g hg
    apply W.second t ht g core H e0 e1 e
    intro j hj h2 he
    apply P _ (by rw [leaves_rev];exact H.leaf e0 e1 hj h2)
    intro w
    have := H.inj j hj 2 (by decide) (w.trans e2.symm)
    subst j;subst t;contradiction
  have L : Contained b limitD := by
    intro t ht hb
    exact (Bool.and_eq_true _ _).mpr ⟨W.isolated H e0 e1 e2 e S t ht hb,
      W.short H e (by decide) (e1.symm ▸ n) _ ht hb⟩
  have F := W.ready.testBound (checkSecond z hz) B L
  have := delta_nn D Q c a h
  rw [payout,W.scores,vv];omega

lemma Place.twinPlus (A : Place D R Q c a) (hi : i ∈ leaves c a Q)
    (core : core2 c a ∈ D) (S : separate D c a i Q)
    (T : restT D c a i Q) (n : shortOf D c Q) (m : shortOf D a Q)
    (h : ¬tiny D Q) (z) (hz : z < 4) :
    (twinFloor z : ℤ) - 12 ≤ payout D R Q c a z := by
  obtain ⟨b,f,W,H,e0,e1,e2,e⟩ := A.pin hi
  have B : Allows b twinS := by
    intro t ht hb
    simp only [twinS,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at hb
    rcases hb with g|⟨g,hg⟩
    · exact W.begin core t ht g
    exact W.remaining H e0 e1 e2 e T t ht g hg
  have L : Contained b limitT := by
    intro t ht hb
    have V := W.short H e (by decide : 0 < 6) (e0.symm ▸ n) _ ht hb
    have Y := W.short H e (by decide : 1 < 6) (e1.symm ▸ m) _ ht hb
    refine (Bool.and_eq_true _ _).mpr ⟨W.isolated H e0 e1 e2 e S t ht hb,?_⟩
    simp only [both,Bool.and_eq_true,Bool.or_eq_true] at *
    tauto
  have F := W.ready.testBound (checkTwin z hz) B L
  have := delta_nn D Q c a h
  rw [payout,W.scores,vv];omega
end OMA.TwoActive

namespace OMA.TwoActive
open Finset
variable {α : Type*} [DecidableEq α]
variable {D : Finset (Finset α)} {R U L : Finset α} {c a i j : α} {ι : α → α}
variable {q r s : Finset α × Finset α}

lemma hflip_in (h : Hf (core2 c a) U ι q) (hi : i ∈ leaves c a q.1)
    (hj : ι i ∈ leaves c a U) : ι i ∈ leaves c a (tf i (ι i) q).1 :=
  mem_sdiff.mpr ⟨by rw [h.flip_eq hi];exact mem_insert_self _ _, (mem_sdiff.mp hj).2⟩
lemma hflip_out (h : Hf (core2 c a) U ι q) (hi : i ∈ leaves c a q.1)
    (hj : j ∈ leaves c a (tf i (ι i) q).1) (n : j ≠ ι i) : j ∈ leaves c a q.1 := by
  obtain ⟨k,g⟩ := mem_sdiff.mp hj
  rw [h.flip_eq hi] at k
  exact mem_sdiff.mpr ⟨(mem_erase.mp ((mem_insert.mp k).resolve_left n)).2,g⟩
lemma hflip_keep (h : Hf (core2 c a) U ι q) (hi : i ∈ leaves c a q.1)
    (hj : j ∈ leaves c a q.1) (n : j ≠ i) : j ∈ leaves c a (tf i (ι i) q).1 := by
  obtain ⟨k,g⟩ := mem_sdiff.mp hj
  exact mem_sdiff.mpr ⟨by rw [h.flip_eq hi];exact mem_insert_of_mem (mem_erase.mpr ⟨n,k⟩),g⟩

lemma Arena.keepT (_A : Arena D R c a U ι) (h : Hf (core2 c a) U ι q)
    (hi : i ∈ leaves c a q.1) (T : Trip D c a q.1) :
    restT D c a (ι i) (tf i (ι i) q).1 :=
  fun _ hj n => T _ (hflip_out h hi hj n)
lemma Arena.keepC (_A : Arena D R c a U ι) (h : Hf (core2 c a) U ι q)
    (hi : i ∈ leaves c a q.1) (T : Hub D c a q.1) :
    restC D c a (ι i) (tf i (ι i) q).1 :=
  fun _ hj n => T _ (hflip_out h hi hj n)
lemma Arena.keepD (_A : Arena D R c a U ι) (h : Hf (core2 c a) U ι q)
    (hi : i ∈ leaves c a q.1) (T : Hub D a c q.1) :
    restC D a c (ι i) (tf i (ι i) q).1 := by
  simp only [Hub,restC,leaves_rev c a] at T ⊢
  exact fun _ hj n => T _ (hflip_out h hi hj n)

lemma Arena.keepShort (A : Arena D R c a U ι) (h : Hf (core2 c a) U ι q)
    (hi : i ∈ leaves c a q.1) (V : q.1 ∈ D) {u} (T : smallAt D q.1 u) :
    shortOf D u (tf i (ι i) q).1 := by
  intro t ht hs hn
  have K := T _ (A.fam.cl _ V _ ht) inter_subset_left fun x => hn (mem_inter.mp x).2
  have J := (h.full_flip hi hs).2
  omega
lemma Arena.keepBig (_A : Arena D R c a U ι) (h : Hf (core2 c a) U ι q)
    (hi : i ∈ leaves c a q.1) (T : largeAt D q.1 i) : ¬tiny D (tf i (ι i) q).1 := by
  obtain ⟨t,ht,hs,hn,k⟩ := T
  have sub : t ⊆ (tf i (ι i) q).1 := by
    rw [h.flip_eq hi]
    exact (subset_erase.mpr ⟨hs,hn⟩).trans (subset_insert _ _)
  intro x
  have := x _ ht sub;omega

lemma Arena.meet_sep (A : Arena D R c a U ι) (h : Hf (core2 c a) U ι q)
    (hi : i ∈ leaves c a q.1) (F : ¬member3 D c a (ι i))
    (V : ¬separate D c a (ι i) q.2) : separate D c a (ι i) (tf i (ι i) q).1 := by
  unfold separate at V
  push Not at V
  obtain ⟨S,hs,us,cs,ds,is⟩ := V
  intro T ht ut ct dt it
  have E : S ∩ T = ({c,a,ι i} : Finset α) := by
    ext x
    rw [mem_inter,mem_insert,mem_insert,mem_singleton]
    constructor
    · rintro ⟨xs,xt⟩
      have m := ut xt
      rw [h.flip_eq hi] at m
      rcases mem_insert.mp m with e|e
      · exact Or.inr (Or.inr e)
      have I : x ∈ q.1 ∩ q.2 := mem_inter.mpr ⟨(mem_erase.mp e).2,us xs⟩
      rw [h.2.2.1,core2,mem_insert,mem_singleton] at I
      tauto
    rintro (rfl|rfl|rfl) <;> exact ⟨by assumption,by assumption⟩
  exact F (by rw [member3,← E];exact A.fam.cl _ hs _ ht)

lemma Place.reg (A : Place D R L c a) (core : core2 c a ∈ D)
    (hi : i ∈ leaves c a L) (F : ¬member3 D c a i) : regular D R L c a :=
  (A.core_cases core).resolve_right (fun k => F (k.fields.2.1 i hi))

lemma Arena.toRight (A : Arena D R c a U ι) (h : Hf (core2 c a) U ι q)
    (hi : i ∈ leaves c a q.1) : ι i ∈ leaves c a q.2 :=
  (h.hereR (A.inv i (h.here hi)).1).mpr (h.mate hi)
lemma Arena.turned (A : Arena D R c a U ι) (h : Hf (core2 c a) U ι q)
    (hi : i ∈ leaves c a q.1) : i ∈ leaves c a (tf i (ι i) q).2 := by
  have h' := h.flip A.inv (h.here hi)
  rw [h'.hereR (h.here hi),tf,mem_fl_left]
  exact h.mate hi

def turn (ι : α → α) (i : α) (q : Finset α × Finset α) := (tf i (ι i) q).swap
lemma turn_turn (ι : α → α) (i : α) (q : Finset α × Finset α) :
    turn ι i (turn ι i q) = q := tf_tf i (ι i) q
lemma Arena.rotate (A : Arena D R c a U ι) (h : Hf (core2 c a) U ι q)
    (hi : i ∈ leaves c a q.1) : Hf (core2 c a) U ι (turn ι i q) :=
  (h.flip A.inv (h.here hi)).swap A.inv

noncomputable def duo (D : Finset (Finset α)) (R : Finset α) (c a : α) (ι : α → α) (i : α)
    (q : Finset α × Finset α) :=
  amount2 D R c a q + amount2 D R c a (turn ι i q)

lemma duo_turn (D : Finset (Finset α)) (R : Finset α) (c a : α) (ι : α → α)
    (i : α) (q : Finset α × Finset α) : duo D R c a ι i (turn ι i q) = duo D R c a ι i q := by
  rw [duo,turn_turn,duo,add_comm]
end OMA.TwoActive

namespace OMA.TwoActive
open Finset
variable {α : Type*} [DecidableEq α]
variable {D : Finset (Finset α)} {R U L : Finset α} {c a i j : α} {ι : α → α}
variable {q r s : Finset α × Finset α}

def debt0 (m z : ℕ) : ℤ := if z = 3 then -4 else 4 - 4 * ((P m + Qn m : ℕ) : ℤ)
def worst (z : ℕ) : ℤ := if z = 3 then -22 else -11
def plusFloor (z k : ℕ) : ℤ :=
  if z = 1 then starFloor k - (12:ℤ)
  else if z = 2 then starFloor (mirror k) - (12:ℤ)
  else twinFloor k - (12:ℤ)
def basicCost (z : ℕ) : ℤ := if z = 0 then 0 else if z = 3 then -4 else -12

lemma center.range (A : Place D R L c a) (E : center D R L c a) :
    1 ≤ disc D R L c a ∧ disc D R L c a ≤ 3 ∧ debt0 (tint D c a L) (disc D R L c a) ≤
      payout D R L c a 0 ∧ basicCost (disc D R L c a) ≤ debt0 (tint D c a L) (disc D R L c a) := by
  have K := E.fields.2.2
  have B := t_bounds A
  unfold limited at K
  refine ⟨by omega,by omega,center.floor A E,?_⟩
  unfold basicCost debt0
  split_ifs <;> omega
lemma center.single (A : Place D R L c a) (E : center D R L c a) :
    (disc D R L c a = 1 → Hub D c a L) ∧ (disc D R L c a = 2 → Hub D a c L) ∧
    (disc D R L c a = 3 → ∀ i ∈ leaves c a L, col D c a i = 0) := by
  have K := E.fields.2.2
  unfold limited at K
  rw [hub_test A,hub_test_rev A]
  exact ⟨by omega,by omega,fun e => all_zero A (by omega)⟩
lemma center.sharp (A : Place D R L c a) (E : center D R L c a) (hi : i ∈ leaves c a L)
    (u : col D c a i ≠ 1) (v : col D c a i ≠ 2) :
    -8 ≤ payout D R L c a 0 := by
  have b (k) (n : col D c a i ≠ k) : (colorSet D c a L k).card ≤ 3 := by
    have H : colorSet D c a L k ⊆ (leaves c a L).erase i := by
      intro j hj
      obtain ⟨e,g⟩ := color_mem.mp hj
      exact mem_erase.mpr ⟨fun h => n (h ▸ g),e⟩
    have B := card_le_card H
    rwa [card_erase_of_mem hi,A.four] at B
  have K := E.fields.2.2
  have M := center.floor A E
  have U1 := b 1 u
  have U2 := b 2 v
  rw [← (counts A).1] at U1
  rw [← (counts A).2.1] at U2
  unfold limited at K
  split at M <;> omega

lemma regular.bounds (E : regular D R L c a) (z) (hz : z < 4) :
    worst z ≤ payout D R L c a z := by
  unfold regular at E
  interval_cases z <;> norm_num [worst] <;> omega

lemma Arena.arrears (A : Arena D R c a U ι) (h : Hf (core2 c a) U ι q)
    (hi : i ∈ leaves c a q.1) (F : ¬member3 D c a (ι i)) (core : core2 c a ∈ D)
    (V : amount2 D R c a q < 0) : center D R q.1 c a ∧ separate D c a (ι i) (turn ι i q).2 := by
  have B : Place D R q.2 c a := A.place (h.swap A.inv)
  have J := B.reg core (A.toRight h hi) F
  have P := A.place h
  rcases P.core_cases core with u|u
  · rw [amount2,J.1,u.1] at V
    have := J.2.1
    have := u.2.1
    omega
  refine ⟨u,A.meet_sep h hi F ?_⟩
  intro g
  have Y := B.lone (A.toRight h hi) core g _ (disc_lt D R q.1 c a)
  have X := (center.range P u).2.2
  have n := (center.range P u).1
  rw [amount2,J.1] at V
  unfold basicCost at X
  unfold sepFloor at Y
  split_ifs at Y X <;> omega

lemma Arena.boost (A : Arena D R c a U ι) (h : Hf (core2 c a) U ι q)
    (hi : i ∈ leaves c a q.1) (F : ¬member3 D c a (ι i)) (core : core2 c a ∈ D)
    (V : amount2 D R c a q < 0) (z) (hz : z < 4) :
    plusFloor (disc D R q.1 c a) z ≤ payout D R (turn ι i q).2 c a z := by
  obtain ⟨X,S⟩ := A.arrears h hi F core V
  have P := A.place h
  have B : Place D R (tf i (ι i) q).1 c a := A.place (h.flip A.inv (h.here hi))
  have J := hflip_in h hi (A.inv i (h.here hi)).1
  have T := A.keepT h hi X.fields.2.1
  have G := A.keepBig h hi (X.big hi)
  have U1 := fun n => A.keepShort h hi X.1 (X.2.2.2.2.1 n)
  have U2 := fun n => A.keepShort h hi X.1 (X.2.2.2.2.2.1 n)
  have W := center.single P X
  unfold plusFloor
  split
  · next e => exact B.firstPlus J core S T (A.keepC h hi (W.1 e)) (U1 (by omega)) G z hz
  next e =>
    split
    · next f => exact B.secondPlus J core S T (A.keepD h hi (W.2.1 f)) (U2 e) G z hz
    next f => exact B.twinPlus J core S T (U1 f) (U2 e) G z hz

end OMA.TwoActive

namespace OMA.TwoActive
open Finset
variable {α : Type*} [DecidableEq α]
variable {D : Finset (Finset α)} {R U L : Finset α} {c a i j : α} {ι : α → α}
variable {q r s : Finset α × Finset α}
def opposed (z k : ℕ) := (z = 1 ∧ k = 2) ∨ (z = 2 ∧ k = 1)
def clash (D : Finset (Finset α)) (R : Finset α) (c a : α) (ι : α → α) (i : α)
    (q : Finset α × Finset α) :=
  center D R q.1 c a ∧ center D R (turn ι i q).1 c a ∧
    opposed (disc D R q.1 c a) (disc D R (turn ι i q).1 c a)
lemma pair_table (z k : ℕ) (hz : 1 ≤ z) (hz' : z ≤ 3) (hk : k < 4)
    (h : basicCost z + worst z + basicCost k + plusFloor z k < 0) :
    opposed z k ∨ (z = 3 ∧ (k = 1 ∨ k = 2)) := by
  interval_cases z <;> interval_cases k <;> first | exact (by unfold opposed;decide) | contradiction

lemma Arena.splitCost (A : Arena D R c a U ι) (h : Hf (core2 c a) U ι q)
    (hi : i ∈ leaves c a q.1) (F : ¬member3 D c a (ι i)) (core : core2 c a ∈ D)
    (V : amount2 D R c a q < 0) :
    payout D R q.1 c a 0 + worst (disc D R q.1 c a) + payout D R (turn ι i q).1 c a 0 +
      plusFloor (disc D R q.1 c a) (disc D R (turn ι i q).1 c a) ≤ duo D R c a ι i q := by
  have B : Place D R q.2 c a := A.place (h.swap A.inv)
  have J := B.reg core (A.toRight h hi) F
  have G : Place D R (turn ι i q).2 c a := A.place ((A.rotate h hi).swap A.inv)
  have K := G.reg core (A.toRight (A.rotate h hi) (A.turned h hi)) F
  have X := J.bounds _ (disc_lt D R q.1 c a)
  have Y := A.boost h hi F core V _ (disc_lt D R (turn ι i q).1 c a)
  rw [duo,amount2,amount2,J.1,K.1]
  omega

lemma hub_notZero (H : Hub D c a L) (hi : i ∈ leaves c a L) : col D c a i ≠ 0 :=
  fun e => (col_zero.mp e).1 (H _ hi)
lemma hub_notZero' (H : Hub D a c L) (hi : i ∈ leaves c a L) : col D c a i ≠ 0 :=
  fun e => (col_zero.mp e).2 (H _ (by rw [leaves_rev];exact hi))

lemma Arena.clashL (A : Arena D R c a U ι) (h : Hf (core2 c a) U ι q)
    (hi : i ∈ leaves c a q.1) (F : ¬member3 D c a (ι i)) (core : core2 c a ∈ D)
    (V : amount2 D R c a q < 0) (Y : duo D R c a ι i q < 0) :
    clash D R c a ι i q ∧ -15 ≤ duo D R c a ι i q := by
  have P := A.place h
  have B := A.place (A.rotate h hi)
  have J : i ∈ leaves c a (turn ι i q).1 := A.turned h hi
  have X := (A.arrears h hi F core V).1
  obtain ⟨xv,xw,x0,x1⟩ := center.range P X
  have g := A.splitCost h hi F core V
  have L : basicCost (disc D R (turn ι i q).1 c a) ≤ payout D R (turn ι i q).1 c a 0 := by
    rcases B.core_cases core with u|u
    · rw [u.1];exact u.2.1
    have := (center.range B u).2.2
    omega
  have N := disc_lt D R (turn ι i q).1 c a
  have F1 := pair_table _ _ xv xw N (by omega)
  have W : center D R (turn ι i q).1 c a := by
    refine (B.core_cases core).resolve_left ?_
    intro u
    have := u.1
    unfold opposed at F1
    omega
  have s := center.single P X
  have t := center.single B W
  have E : opposed (disc D R q.1 c a) (disc D R (turn ι i q).1 c a) := by
    rcases F1 with p|⟨d,e|e⟩
    · exact p
    · exact (hub_notZero (t.1 e) J (s.2.2 d i hi)).elim
    exact (hub_notZero' (t.2.1 e) J (s.2.2 d i hi)).elim
  refine ⟨⟨X,W,E⟩,?_⟩
  have C : ({c,i} : Finset α) ∈ D ∧ ({a,i} : Finset α) ∈ D := by
    rcases E with ⟨u,v⟩|⟨u,v⟩
    · exact ⟨s.1 u i hi,t.2.1 v i (by rw [leaves_rev];exact J)⟩
    exact ⟨t.1 v i J,s.2.1 u i (by rw [leaves_rev];exact hi)⟩
  have m : col D c a i ≠ 1 := fun e => (col_one.mp e).2 C.2
  have n : col D c a i ≠ 2 := fun e => (col_two.mp e).1 C.1
  have := center.sharp P X hi m n
  have := center.sharp B W J m n
  rcases E with ⟨u,v⟩|⟨u,v⟩ <;> rw [u,v] at g <;> norm_num [worst,plusFloor,starFloor,mirror] at g <;> omega

lemma Arena.deficit (A : Arena D R c a U ι) (h : Hf (core2 c a) U ι q)
    (hi : i ∈ leaves c a q.1) (F : ¬member3 D c a (ι i)) (core : core2 c a ∈ D)
    (Y : duo D R c a ι i q < 0) : clash D R c a ι i q ∧ -15 ≤ duo D R c a ι i q := by
  by_cases e : amount2 D R c a q < 0
  · exact A.clashL h hi F core e Y
  have v : amount2 D R c a (turn ι i q) < 0 := by unfold duo at Y;omega
  have V := A.clashL (A.rotate h hi) (A.turned h hi) F core v (by rwa [duo_turn])
  rw [duo_turn,clash,turn_turn] at V
  exact ⟨⟨V.1.2.1,V.1.1,by
    rcases V.1.2.2 with ⟨x,y⟩|⟨x,y⟩
    · exact Or.inr ⟨y,x⟩
    exact Or.inl ⟨y,x⟩⟩,V.2⟩
end OMA.TwoActive

namespace OMA.TwoActive
open Finset
variable {α : Type*} [DecidableEq α]
variable {D : Finset (Finset α)} {R U L : Finset α} {c a i j : α} {ι : α → α}
variable {q r s : Finset α × Finset α}

structure facing (D : Finset (Finset α)) (c a : α) (ι : α → α) (i : α)
    (q : Finset α × Finset α) : Prop where
  x : Hub D c a q.1
  y : Hub D a c (turn ι i q).1
  v : Trip D c a q.1
  w : Trip D c a (turn ι i q).1
  p : 2 ≤ (colorSet D c a q.1 1).card
  s : 2 ≤ (colorSet D c a (turn ι i q).1 2).card

def across (D : Finset (Finset α)) (c a : α) (ι : α → α) (i : α) (U : Finset α) (j : α) :=
  j ∈ leaves c a U ∧ j ≠ i ∧ j ≠ ι i ∧ col D c a j = 1 ∧ col D c a (ι j) = 2

lemma Arena.fronts (A : Arena D R c a U ι) (h : Hf (core2 c a) U ι q)
    (hi : i ∈ leaves c a q.1) (E : clash D R c a ι i q) :
    facing D c a ι i q ∨ facing D c a ι i (turn ι i q) := by
  have B := A.place h
  have C := A.place (A.rotate h hi)
  obtain ⟨X,Y,z⟩ := E
  have H := X.fields.2.2
  have K := Y.fields.2.2
  unfold limited at H K
  rcases z with ⟨e,g⟩|⟨e,g⟩
  · left
    exact ⟨(center.single B X).1 e,(center.single C Y).2.1 g,X.fields.2.1,Y.fields.2.1,
      by rw [← (counts B).1];omega,by rw [← (counts C).2.1];omega⟩
  right
  refine ⟨(center.single C Y).1 g,by rw [turn_turn];exact (center.single B X).2.1 e,
    Y.fields.2.1,by rw [turn_turn];exact X.fields.2.1,
    by rw [← (counts C).1];omega,by rw [turn_turn,← (counts B).2.1];omega⟩

lemma Arena.inv_ne (A : Arena D R c a U ι) (hi : i ∈ leaves c a U)
    (hj : j ∈ leaves c a U) (hne : j ≠ i) : ι j ≠ ι i :=
  fun e => hne (by rw [← (A.inv _ hj).2,e,(A.inv _ hi).2])
lemma Arena.toTurn (A : Arena D R c a U ι) (h : Hf (core2 c a) U ι q)
    (hi : i ∈ leaves c a q.1) (hj : j ∈ leaves c a q.1) (hne : j ≠ i) :
    ι j ∈ leaves c a (turn ι i q).1 := by
  have M : ι j ≠ i := fun e => h.mate hj (e.symm ▸ (mem_sdiff.mp hi).1)
  have N := A.inv_ne (h.here hi) (h.here hj) hne
  have K := A.toRight h hj
  simpa only [turn,tf,Prod.fst_swap,leaves,mem_sdiff,mem_fl_ne M N] using K

lemma Arena.chooseAcross (A : Arena D R c a U ι) (h : Hf (core2 c a) U ι q)
    (hi : i ∈ leaves c a q.1) (E : facing D c a ι i q) :
    ∃ j, across D c a ι i U j := by
  let X := colorSet D c a q.1 1
  let Y := colorSet D c a (turn ι i q).1 2
  have I : i ∈ leaves c a (turn ι i q).1 := A.turned h hi
  have P (j) (hj : j ∈ X) : j ≠ i := by
    intro e;subst j
    exact (col_one.mp (color_mem.mp hj).2).2 (E.y _ (by rw [leaves_rev];exact I))
  have C : (X.image ι).card = X.card := card_image_of_injOn fun m hm n hn e =>
    by_contra fun g => A.inv_ne (h.here (color_mem.mp hn).1) (h.here (color_mem.mp hm).1) g e
  have sub : X.image ι ∪ Y ⊆ (leaves c a (turn ι i q).1).erase i := by
    intro k hk
    rcases mem_union.mp hk with v|v
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp v
      have K := (color_mem.mp hj).1
      exact mem_erase.mpr ⟨fun e => h.mate K (e.symm ▸ (mem_sdiff.mp hi).1),
        A.toTurn h hi K (P _ hj)⟩
    obtain ⟨k',g⟩ := color_mem.mp v
    exact mem_erase.mpr ⟨fun e => (col_two.mp g).1 (E.x _ (e.symm ▸ hi)),k'⟩
  have N : ¬Disjoint (X.image ι) Y := by
    intro n
    have B := card_le_card sub
    rw [card_union_of_disjoint n,C,card_erase_of_mem I,(A.place (A.rotate h hi)).four] at B
    have J : 2 ≤ X.card := E.p
    have K : 2 ≤ Y.card := E.s
    omega
  obtain ⟨k,hk,hk'⟩ := not_disjoint_iff.mp N
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
  have L := (color_mem.mp hj).1
  exact ⟨j,h.here L,P _ hj,h.other hi L (P _ hj),(color_mem.mp hj).2,(color_mem.mp hk').2⟩

lemma Arena.directed (A : Arena D R c a U ι) (h : Hf (core2 c a) U ι q)
    (hi : i ∈ leaves c a q.1) (E : facing D c a ι i q) (e : across D c a ι i U j) :
    j ∈ leaves c a q.1 ∧ ι j ∈ leaves c a (turn ι i q).1 := by
  obtain ⟨K,n,m,u,-⟩ := e
  have B : j ∈ leaves c a q.1 := by
    rcases h.split K with k|k
    · exact k
    have J : j ∈ leaves a c (turn ι i q).1 := by
      rw [leaves_rev]
      simpa only [turn,tf,Prod.fst_swap,leaves,mem_sdiff,mem_fl_ne n m] using k
    exact ((col_one.mp u).2 (E.y _ J)).elim
  exact ⟨B,A.toTurn h hi B n⟩
end OMA.TwoActive

namespace OMA.TwoActive
open Finset
variable {α : Type*} [DecidableEq α]
variable {D : Finset (Finset α)} {R U L : Finset α} {c a i j : α} {ι : α → α}
variable {q r s : Finset α × Finset α}

lemma Arena.moving (A : Arena D R c a U ι) (I : i ∈ leaves c a U)
    (J : j ∈ leaves c a U) (n : j ≠ i) (m : j ≠ ι i) :
    turn ι i (tf j (ι j) q) = tf (ι j) (ι (ι j)) (turn ι i q) := by
  have K : ι j ≠ i := fun e => m (by rw [← (A.inv j J).2,e])
  have B := A.inv_ne I J n
  have E (L : Finset α) : fl i (ι i) (fl j (ι j) L) = fl j (ι j) (fl i (ι i) L) := by
    ext x
    simp only [mem_fl]
    by_cases h : x = i
    · subst x;simp [Equiv.swap_apply_of_ne_of_ne n.symm K.symm,
        Equiv.swap_apply_of_ne_of_ne m.symm B.symm]
    by_cases g : x = ι i
    · subst x;simp [Equiv.swap_apply_of_ne_of_ne n.symm K.symm,
        Equiv.swap_apply_of_ne_of_ne m.symm B.symm]
    by_cases k : x = j
    · subst x;simp [Equiv.swap_apply_of_ne_of_ne n m,Equiv.swap_apply_of_ne_of_ne K B]
    by_cases l : x = ι j
    · subst x;simp [Equiv.swap_apply_of_ne_of_ne n m,Equiv.swap_apply_of_ne_of_ne K B]
    simp [Equiv.swap_apply_of_ne_of_ne h g,Equiv.swap_apply_of_ne_of_ne k l]
  rw [(A.inv j J).2]
  have F : tf (ι j) j (turn ι i q) = tf j (ι j) (turn ι i q) := by
    simp only [tf,fl,Equiv.swap_comm (ι j) j]
  rw [F]
  exact Prod.ext (E q.2) (E q.1)

lemma Arena.good (A : Arena D R c a U ι) (h : Hf (core2 c a) U ι q)
    (hi : i ∈ leaves c a q.1) (F : ¬member3 D c a (ι i)) (core : core2 c a ∈ D)
    (T : Trip D c a q.1) (p : 0 < (colorSet D c a q.1 1).card)
    (v : 0 < (colorSet D c a q.1 2).card) (n : ∀ j ∈ leaves c a q.1, col D c a j ≠ 0) :
    8 ≤ amount2 D R c a q := by
  have B : Place D R q.2 c a := A.place (h.swap A.inv)
  have J := B.reg core (A.toRight h hi) F
  have C := A.place h
  have K : Rn (tint D c a q.1) = 0 := by
    rw [(counts C).2.2]
    by_contra! e
    obtain ⟨j,hj,b⟩ := missing C (Nat.pos_of_ne_zero e)
    exact n j hj b
  have V := C.mix_pos T (by rwa [(counts C).1]) (by rwa [(counts C).2.1]) K
  rw [amount2,J.1,V.1,payout]
  have U1 := flag_nn (bare D c a q.1)
  have U2 := J.2.1
  by_cases t : tiny D q.1
  · have := C.wall t 0 (by decide)
    norm_num [tinyFloor,payout] at this
    omega
  have := delta_nn D q.1 c a t
  omega

lemma Arena.exchange (A : Arena D R c a U ι) (h : Hf (core2 c a) U ι q)
    (hi : i ∈ leaves c a q.1) (F : ¬member3 D c a (ι i)) (core : core2 c a ∈ D)
    (T : Trip D c a q.1) (n : ∀ u ∈ leaves c a q.1, col D c a u ≠ 0)
    (hj : j ∈ leaves c a q.1) (ne : j ≠ i) (M : member3 D c a (ι j))
    (W : (2 ≤ (colorSet D c a q.1 1).card ∧ col D c a (ι j) = 2) ∨
      (2 ≤ (colorSet D c a q.1 2).card ∧ col D c a (ι j) = 1)) :
    8 ≤ amount2 D R c a (tf j (ι j) q) := by
  have B := hflip_in h hj (A.inv j (h.here hj)).1
  have C : Trip D c a (tf j (ι j) q).1 := by
    intro u hu
    by_cases v : u = ι j
    · rwa [v]
    exact T _ (hflip_out h hj hu v)
  have L (k) (p : 2 ≤ (colorSet D c a q.1 k).card) :
      0 < (colorSet D c a (tf j (ι j) q).1 k).card := by
    have H : ((colorSet D c a q.1 k).erase j).Nonempty := by
      rw [← card_pos]
      by_cases e : j ∈ colorSet D c a q.1 k
      · rw [card_erase_of_mem e];omega
      rw [erase_eq_of_notMem e];omega
    obtain ⟨t,ht⟩ := H
    obtain ⟨n',ht⟩ := mem_erase.mp ht
    obtain ⟨ht,g⟩ := color_mem.mp ht
    exact present (hflip_keep h hj ht n') g
  apply A.good (h.flip A.inv (h.here hj)) (hflip_keep h hj hi ne.symm) F core C
  · rcases W with ⟨p,-⟩|⟨-,e⟩
    · exact L 1 p
    exact present B e
  · rcases W with ⟨-,e⟩|⟨p,-⟩
    · exact present B e
    exact L 2 p
  intro t ht
  by_cases e : t = ι j
  · rw [e];omega
  exact n _ (hflip_out h hj ht e)

lemma Arena.gain (A : Arena D R c a U ι) (h : Hf (core2 c a) U ι q)
    (hi : i ∈ leaves c a q.1) (F : ¬member3 D c a (ι i)) (core : core2 c a ∈ D)
    (E : facing D c a ι i q) (e : across D c a ι i U j) :
    16 ≤ duo D R c a ι i (tf j (ι j) q) := by
  obtain ⟨J,M⟩ := A.directed h hi E e
  obtain ⟨g,n,m,u,v⟩ := e
  have B := A.exchange h hi F core E.v (fun _ x => hub_notZero E.x x) J n (E.w _ M)
    (Or.inl ⟨E.p,v⟩)
  have K : ι j ≠ i := fun z => m (by rw [← (A.inv j g).2,z])
  have C := A.exchange (A.rotate h hi) (A.turned h hi) F core E.w
    (fun _ x => hub_notZero' E.y x) M K (by rw [(A.inv j g).2];exact E.v _ J)
    (Or.inr ⟨E.s,by rw [(A.inv j g).2];exact u⟩)
  rw [duo,A.moving (h.here hi) g n m]
  omega

lemma Arena.gainBoth (A : Arena D R c a U ι) (h : Hf (core2 c a) U ι q)
    (hi : i ∈ leaves c a q.1) (F : ¬member3 D c a (ι i)) (core : core2 c a ∈ D)
    (E : clash D R c a ι i q) (e : across D c a ι i U j) :
    16 ≤ duo D R c a ι i (tf j (ι j) q) := by
  rcases A.fronts h hi E with k|k
  · exact A.gain h hi F core k e
  have G := A.gain (A.rotate h hi) (A.turned h hi) F core k e
  rw [← duo_turn D R c a ι i (tf j (ι j) q),
    A.moving (h.here hi) e.1 e.2.1 e.2.2.1,(A.inv j e.1).2]
  simpa only [tf,fl,Equiv.swap_comm (ι j) j] using G
end OMA.TwoActive

namespace OMA.TwoActive
open Finset
variable {α : Type*} [DecidableEq α]
variable {D : Finset (Finset α)} {R U L : Finset α} {c a i j : α} {ι : α → α}
variable {q r s : Finset α × Finset α}
variable [Fintype α]

lemma duo_swap (D : Finset (Finset α)) (R : Finset α) (c a : α) (ι : α → α)
    (i : α) (q : Finset α × Finset α) : duo D R c a ι i q.swap = duo D R c a ι i q := by
  have E : turn ι i q.swap = (turn ι i q).swap := rfl
  rw [duo,duo,E,amount2_swap,amount2_swap]

lemma Arena.resolve (A : Arena D R c a U ι) (h : Hf (core2 c a) U ι q)
    (I : i ∈ leaves c a U) (F : ¬member3 D c a (ι i)) (core : core2 c a ∈ D)
    (Y : duo D R c a ι i q < 0) : (∃ j, across D c a ι i U j) ∧ -15 ≤ duo D R c a ι i q ∧
      ∀ j, across D c a ι i U j → 16 ≤ duo D R c a ι i (tf j (ι j) q) := by
  have J (r : Finset α × Finset α) (g : Hf (core2 c a) U ι r) (hi : i ∈ leaves c a r.1)
      (v : duo D R c a ι i r < 0) : (∃ j, across D c a ι i U j) ∧ -15 ≤ duo D R c a ι i r ∧
      ∀ j, across D c a ι i U j → 16 ≤ duo D R c a ι i (tf j (ι j) r) := by
    obtain ⟨E,k⟩ := A.deficit g hi F core v
    refine ⟨?_,k,fun j e => A.gainBoth g hi F core E e⟩
    rcases A.fronts g hi E with e|e
    · exact A.chooseAcross g hi e
    exact A.chooseAcross (A.rotate g hi) (A.turned g hi) e
  rcases h.split I with e|e
  · exact J q h e Y
  obtain ⟨t,p,u⟩ := J q.swap (h.swap A.inv) e (by rwa [duo_swap])
  rw [duo_swap] at p
  refine ⟨t,p,fun j g => ?_⟩
  rw [← duo_swap]
  exact u j g

lemma Arena.dual (A : Arena D R c a U ι) (I : i ∈ leaves c a U)
    (F : ¬member3 D c a (ι i)) (core : core2 c a ∈ D) :
    0 ≤ ∑ q ∈ space c a U ι, duo D R c a ι i q := by
  let S := space c a U ι
  let d := duo D R c a ι i
  by_cases E : ∀ q ∈ S, 0 ≤ d q
  · exact sum_nonneg E
  push Not at E
  obtain ⟨r,hr,v⟩ := E
  obtain ⟨j,e⟩ := (A.resolve (in_space.mp hr) I F core v).1
  have B (q) (hq : q ∈ S) (m : d q < 0) : -15 ≤ d q ∧ 16 ≤ d (tf j (ι j) q) := by
    obtain ⟨k,g⟩ := (A.resolve (in_space.mp hq) I F core m).2
    exact ⟨k,g j e⟩
  have K : 0 ≤ ∑ q ∈ S, (d q + d (tf j (ι j) q)) := by
    refine sum_nonneg fun q hq => ?_
    by_cases v : d q < 0
    · have := B q hq v;omega
    by_cases w : d (tf j (ι j) q) < 0
    · have L := B _ (A.flip hq e.1) w
      rw [tf_tf] at L
      omega
    omega
  rw [sum_add_distrib,permute_sum _ (fun _ x => A.flip x e.1) (tf_tf _ _) d] at K
  change 0 ≤ ∑ q ∈ S, d q
  unfold S at *
  omega

lemma Arena.notTrip (A : Arena D R c a U ι) (F : ¬Trip D c a U) :
    0 ≤ ∑ q ∈ space c a U ι, pairPay D R c a q := by
  apply A.collect
  by_cases core : core2 c a ∈ D
  · unfold Trip at F
    push Not at F
    obtain ⟨j,hj,m⟩ := F
    have I := (A.inv j hj).1
    have K := A.dual I (by rwa [(A.inv j hj).2]) core
    unfold duo at K
    have B : ∀ q ∈ space c a U ι, turn ι (ι j) q ∈ space c a U ι :=
      fun q h => A.swap (A.flip h I)
    rw [sum_add_distrib,permute_sum _ B (turn_turn _ _) (amount2 D R c a)] at K
    omega
  refine sum_nonneg fun q hq => ?_
  have h := in_space.mp hq
  exact absent_pay (A.place h) (A.place (h.swap A.inv)) core

lemma Arena.totalPay (A : Arena D R c a U ι) (h : Hf (core2 c a) U ι q) :
    0 ≤ ∑ q ∈ space c a U ι, pairPay D R c a q := by
  by_cases T : Trip D c a U
  · by_cases x : Hub D c a U
    · exact A.hubPay T x
    by_cases y : Hub D a c U
    · exact A.hubPayRev T y
    exact A.noHub h T x y
  exact A.notTrip T
end OMA.TwoActive

namespace OMA.TwoActive
open Finset
variable {α : Type*} [DecidableEq α]
variable {D : Finset (Finset α)} {R U L : Finset α} {c a i j : α} {ι : α → α}
variable {q r s : Finset α × Finset α}

lemma Arena.raw_eq (A : Arena D R c a U ι) (h : Hf (core2 c a) U ι q) :
    vv (GG D R q) = score D R q.1 c a (disc D R q.2 c a) := by
  let L := q.1.filter (· ∈ R)
  let d := fun k => 2 * ee D q.1 k - uu D R q.2 k * ee D q.1 k
  have K : (∑ k ∈ L, d k) = d c + d a := by
    have H : core2 c a ⊆ L := fun i hi => mem_filter.mpr
      ⟨h.common2 hi,A.fam.sing (A.live _ (h.subset (h.common2 hi)))⟩
    rw [← sum_subset H]
    · simp [core2,A.ca]
    intro k hk hn
    have N : k ∉ q.2 := by
      intro e
      have m : k ∈ q.1 ∩ q.2 := mem_inter.mpr ⟨(mem_filter.mp hk).1,e⟩
      exact hn (h.2.2.1 ▸ m)
    rw [show d k = 2 * ee D q.1 k - uu D R q.2 k * ee D q.1 k from rfl,uu_out N,sub_self]
  unfold d at K
  rw [sum_sub_distrib,← mul_sum] at K
  change 2 * xs D R q.1 - GG D R q = _ at K
  rw [score,disc,zone]
  congr 1
  unfold uu at K
  by_cases v : xs D R q.2 < 0 <;> by_cases x : ee D q.2 c < 0 <;> by_cases y : ee D q.2 a < 0 <;>
    norm_num [v,x,y,amount] at K ⊢ <;> omega

variable [Fintype α]
lemma Arena.result (A : Arena D R c a U ι) (h : Hf (core2 c a) U ι r) :
    0 ≤ ∑ q ∈ space c a U ι, vv (GG D R q) := by
  have E := sum_congr (rfl : space c a U ι = _) fun q hq => A.raw_eq (in_space.mp hq)
  rw [E]
  let f := fun q : Finset α × Finset α => score D R q.1 c a (disc D R q.2 c a)
  have S := permute_sum (A := space c a U ι) Prod.swap (fun _ hv => A.swap hv) (fun _ => rfl) f
  have K := A.totalPay h
  unfold pairPay at K
  rw [sum_add_distrib] at K
  change 0 ≤ (∑ q ∈ space c a U ι, f q) + ∑ q ∈ space c a U ι, f q.swap at K
  rw [S] at K
  change 0 ≤ ∑ q ∈ space c a U ι, f q
  omega
end OMA.TwoActive

open Finset OMA.TwoActive

set_option maxHeartbeats 1000000 in
/-- The matching-cube inequality for four active pairs and two common points.
The initial restrictions involving the signs of the scores are unnecessary. -/
theorem OMA.solution : OMA.R_mo_514705_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro n D R e u g ι h0 hD _ hat hrep huni he hu hg N M hN hM hI hl _ _ _ _ hNs _ hι
  have F : Fam D R := ⟨h0,hD,hat,hrep,huni⟩
  obtain rfl : e = ee D := funext fun Q => funext (he Q)
  obtain rfl : u = uu D R := funext fun Q => funext (hu Q)
  obtain ⟨c,a,hca,E⟩ := card_eq_two.mp hI
  have G : Arena D R c a (N ∪ M) ι := by
    refine ⟨F,hca,?_,?_⟩
    · intro i hi
      exact (mem_union.mp hi).elim (hNs i) (hl i)
    · intro i hi
      rw [core2,← E] at hi ⊢
      exact ⟨(hι i hi).1,(hι i hi).2.1⟩
  have K : Hf (core2 c a) (N ∪ M) ι (N,M) := by
    refine ⟨hN,hM,E,rfl,?_⟩
    intro i hi
    rw [core2,← E] at hi
    exact (hι i hi).2.2
  have hgg (q : Finset (Fin n) × Finset (Fin n)) :
      max (min (g q.1 q.2) 12) (g q.1 q.2 - 12) = vv (GG D R q) := by
    rw [hg q.1 q.2]
    rfl
  simp only [E,hgg]
  refine (G.result K).trans (le_of_eq (sum_congr ?_ (fun _ _ => rfl)))
  ext q
  rw [in_space,mem_filter]
  simp [Hf,core2,mem_powersetCard,and_assoc]
