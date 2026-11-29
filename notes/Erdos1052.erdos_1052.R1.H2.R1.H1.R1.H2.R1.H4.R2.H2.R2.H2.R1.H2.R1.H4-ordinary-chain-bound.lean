import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# A chain-product bound for a unique repeated odd prime 41

The balance equation gives a single incoming factor for every ordinary prime.
Remove the path 3, 5, whose contribution is 8/5. The other paths start at
primes of the form 2^i * 41^j - 1. The presence of 3301 reserves both 13
and 127, since 3302 = 2 * 13 * 127. Checking a rational upper envelope on
the potential successors in each case gives a small-prime product at most
1249971/1000000. The two geometric tails contribute at most 1000000/999999
each. Together these estimates make the balance impossible.

The chain orientation, root factorization, path-cancellation inequality and
geometric-sum proof adapt
@DanielZagaynov's proof in #75374. The hypothesis and the small-prime barrier
come from @7fff-zip's #64898. The exact H4 statement also has an independent finite-window proof submitted
by @ChristFollower873461 in #80273. This file records a different conclusion:
the same prime-support barrier suffices at binary exponent 18 and 41-adic
exponent 3, with 13 present and 1303 absent. The powers of 41 need no
divisibility hypothesis, and 127, 163, and 3361 need no presence hypothesis.
@CBaquero independently described a finite-window direction in desk note
345337. An earlier exponent-divisibility lemma is due to @ZenithRains in
#60350. The balance and uniqueness of ordinary suppliers
are public lemmas from @adammcarter’s original Erdős 1052 reductions.
-/

namespace Repeated41

def A (p : ℕ) : ℚ := ((p : ℚ)+1)/p
def G (p : ℕ) : ℚ := ((p : ℚ)+1)/((p : ℚ)-1)

theorem A_pos {p : ℕ} (hp : 2 ≤ p) : 0 < A p := by
  unfold A
  positivity

theorem one_le_A {p : ℕ} (hp : 2 ≤ p) : 1 ≤ A p := by
  unfold A
  have : (0:ℚ)<p := by exact_mod_cast (show 0<p by omega)
  exact (le_div_iff₀ this).mpr (by linarith)

theorem A_le_G {p : ℕ} (h : 2 ≤ p) : A p ≤ G p := by
  have hp : (2 : ℚ) ≤ p := by exact_mod_cast h
  unfold A G
  apply div_le_div_of_nonneg_left <;> linarith

theorem G_anti {p q : ℕ} (hp : 2 ≤ p) (h : p ≤ q) : G q ≤ G p := by
  have h1 : (2:ℚ) ≤ p := by exact_mod_cast hp
  have h2 : (p:ℚ) ≤ q := by exact_mod_cast h
  unfold G
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

theorem G_edge {p r : ℕ} (hr : 2 ≤ r) (hlt : r < p) (hd : r ∣ p+1) :
    G p * A r ≤ G r := by
  obtain ⟨k,hk⟩ := hd
  have h : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp_all
    omega
  have hn : 2*r ≤ p+1 := by nlinarith
  have hr' : (2 : ℚ) ≤ r := by exact_mod_cast hr
  have hp' : (r : ℚ) < p := by exact_mod_cast hlt
  have hb' : 2*(r : ℚ) ≤ p+1 := by exact_mod_cast hn
  unfold A G
  field_simp
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  nlinarith

structure Row where
  root : ℕ
  num : ℕ
  witnesses : List ℕ
  deriving Inhabited

private def absent83311 : Row :=
  ⟨83311, 10000120502,
    [7, 97, 0, 0, 5, 1103, 67, 7, 0, 0, 11, 499, 53, 0, 5, 23, 0, 71, 0, 5, 41, 7, 827, 0, 5,
     23, 13, 2273, 0, 5, 0, 449, 11, 0, 5, 7, 17, 0, 0, 5, 19, 61, 7, 0, 0, 223, 887, 2309, 0,
     5, 151, 0, 13, 0, 5, 4091, 7, 701, 0, 5, 3187, 41, 59, 0, 5, 0, 4397, 101, 0, 5, 7, 23, 0,
     0, 5, 199, 11, 7, 0, 0, 241, 29, 83, 0, 5]⟩

private def absent43237 : Row :=
  ⟨43237, 10000245739,
    [43, 5, 0, 0, 229]⟩

private def absent41983 : Row :=
  ⟨41983, 10000242773,
    [5, 11, 0, 0, 23, 5, 31, 7, 0, 0, 5, 17, 11, 0, 7, 5, 0]⟩

private def absent26731 : Row :=
  ⟨26731, 10000467627,
    [193]⟩

private def absent17041 : Row :=
  ⟨17041, 10000733536,
    [173]⟩

private def absent16381 : Row :=
  ⟨16381, 10000617909,
    [181, 7, 0, 0, 5, 19, 19, 11, 0, 0, 683, 73, 31, 0, 5, 7, 0, 509, 0, 5, 37, 233, 7, 0, 5,
     23, 313]⟩

private def absent8521 : Row :=
  ⟨8521, 10001907194,
    [0]⟩

private def absent8191 : Row :=
  ⟨8191, 10001838837,
    [0]⟩

private def absent4261 : Row :=
  ⟨4261, 10004254509,
    [0]⟩

private def absent3361 : Row :=
  ⟨3361, 10002998740,
    [11, 7, 0, 0, 5, 131, 19, 17, 0, 0, 191, 11, 31, 0, 5, 7, 0, 19, 0, 5, 41, 67, 7, 0, 5, 193,
     13, 29, 0, 5, 0, 47, 97, 0, 5, 53, 7, 0, 0, 5, 11, 17]⟩

private def absent2131 : Row :=
  ⟨2131, 10008949139,
    [0]⟩

private def absent1663 : Row :=
  ⟨1663, 10006259116,
    [5, 53, 0, 0, 0, 5, 13, 7]⟩

private def absent163 : Row :=
  ⟨163, 10061820190,
    [0, 0, 0, 0, 19, 5, 11, 71, 0, 0, 5, 17, 7, 0, 107, 5, 0, 11, 0, 7, 5, 31, 67, 0, 53, 5, 7,
     0, 0, 11, 0, 47, 103, 0, 103, 5, 109, 0, 0, 11, 5, 31, 19, 0]⟩

private def absent127 : Row :=
  ⟨127, 10078861609,
    [0, 5, 0, 0, 0, 17, 5, 37, 0, 0, 31, 5, 37, 0, 67, 7, 0, 47, 0, 29, 61, 5, 7, 0, 73, 97, 5,
     59, 0, 7, 0, 5, 71, 0, 103, 13, 5, 0, 0, 17, 73, 5, 127, 0, 0, 17, 5, 71, 0, 37, 7, 0, 157,
     0, 19, 11, 5, 7, 0, 29, 31, 5, 11, 0, 7, 0, 5, 101, 0, 23, 211, 5, 0, 0, 13, 137, 5, 11, 0,
     0, 41, 5, 43, 0, 179, 7, 0, 13, 0, 67, 17, 5, 7, 0, 283, 11, 5, 73, 0, 7, 0, 5, 307, 0,
     107, 79, 5, 0, 0, 0, 11, 5, 337, 0, 0, 23, 5, 29, 0, 179, 7, 0, 31, 0, 17, 43, 5, 7, 0,
     139, 19, 5, 11, 0, 7, 0, 5, 227, 0, 13, 61, 5, 0, 0, 109, 59, 5, 131, 0, 0, 11, 5, 13, 0,
     11, 7, 0, 101, 0, 317, 37, 5, 7, 0, 17, 11, 5, 251, 0, 7, 0, 5, 11, 0, 71, 17, 5, 0, 0,
     269, 541, 5, 547, 0, 0, 139, 5, 11, 0, 71, 7, 0, 17, 0, 373, 251, 5, 7, 0, 193, 293, 5, 53,
     0, 7, 0, 5, 23, 0, 11, 83, 5, 0, 0, 643, 31, 5, 13]⟩

private def absent13 : Row :=
  ⟨13, 10778868304,
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 17, 31, 0, 43, 5, 0, 7, 0, 11, 5, 0, 67, 0, 7, 5, 79, 0,
     0]⟩

private def absent7 : Row :=
  ⟨7, 12318706634,
    [0]⟩

private def present52813 : Row :=
  ⟨52813, 10000190509,
    [5, 19, 0, 0, 0, 5, 7, 109, 0, 0, 5, 17, 41, 0, 43, 5, 0, 0, 0, 11, 5, 191, 67, 0, 1069, 5,
     13, 7, 0, 53, 0, 47, 97, 0, 7, 5, 17, 0, 0, 13, 5, 7, 0, 0, 0, 5, 149, 71, 0, 157, 5, 0,
     11, 0]⟩

private def present41983 : Row :=
  ⟨41983, 10000238918,
    [5, 11, 0, 0, 0, 5, 31, 7, 0, 0, 5, 17, 11, 0, 7, 5, 0, 0, 0, 29, 5, 7, 67, 0, 137, 5, 557,
     23, 0, 257, 0, 37, 113, 0, 11, 5, 109, 0, 0, 19, 5, 29, 0, 0, 0, 5, 139, 13, 0, 7, 5, 0,
     103, 0, 71, 5, 0, 43, 0, 53, 5, 41, 2069, 0, 17, 0, 3821, 11, 0, 0, 5, 107, 0, 0, 59, 5,
     97, 7, 0, 0, 5, 17, 0, 0, 7, 5, 0, 131, 0, 11, 5, 7, 67, 0, 89, 0, 19, 139, 0, 13, 0, 19,
     41, 0, 313, 5, 647, 0, 0]⟩

private def present26731 : Row :=
  ⟨26731, 10000467627,
    [193]⟩

private def present26407 : Row :=
  ⟨26407, 10000569204,
    [0]⟩

private def present16381 : Row :=
  ⟨16381, 10000617909,
    [181, 7, 0, 0, 0, 19, 19, 11, 0, 0, 683, 73, 31, 0, 5, 7, 0, 0, 0, 5, 37, 233, 7, 0, 5, 23,
     313]⟩

private def present8191 : Row :=
  ⟨8191, 10001838837,
    [0]⟩

private def present3361 : Row :=
  ⟨3361, 10002978137,
    [11, 7, 0, 0, 0, 131, 19, 17, 0, 0, 191, 11, 31, 0, 5, 7, 0, 0, 0, 5, 41, 67, 7, 0, 5, 193,
     13, 29, 0, 5, 0, 47, 97, 0, 5, 53, 7, 0, 0, 5, 11, 17, 0, 0, 0, 17, 241, 23, 0, 5, 7, 0,
     13, 0, 5, 11, 0, 7, 0, 5, 181, 41, 11, 0, 5, 0, 11, 101, 0, 0, 23, 7, 0, 0, 5, 17, 739, 11,
     0, 0, 241, 61, 0, 0, 5, 7, 0, 37, 0, 5, 79, 13, 7, 0, 5, 0, 17, 313, 0, 5, 0, 19, 41, 0, 5,
     31, 7, 0, 0, 5, 11, 167, 19, 0, 0, 173, 23, 13, 0, 5, 7, 0, 367, 0, 5, 113, 17, 7, 0, 5,
     13, 19, 11, 0, 0, 0, 31, 149, 0, 5, 421, 7, 0, 0, 5, 109, 109, 0, 0, 0, 19, 103, 59, 0, 5,
     7, 0, 137, 0, 5, 0, 37, 7, 0, 5, 11, 73, 31, 0, 0, 0, 503, 29, 0, 5, 263, 7, 0, 0, 5, 769,
     61, 13, 0, 0, 23, 0, 11, 0, 5, 7, 0, 53, 0, 5, 13, 19, 7, 0, 0, 557, 29, 607, 0, 5, 0, 887,
     19, 0, 5, 631, 7, 0, 0, 5, 17, 127, 1429, 0, 0, 11, 13, 67, 0, 5, 0, 0, 11, 0, 5, 29, 11,
     7, 0, 5, 37, 709, 563, 0, 5, 0, 181, 11, 0, 5, 17, 7, 0, 0, 5, 751, 0, 673, 0, 0, 97, 229,
     1123, 0, 5, 7, 0, 17, 0, 0, 859, 41, 7, 0, 5, 59, 43, 37, 0, 5, 0, 83, 0, 0, 5, 29, 7, 0,
     0, 5, 107, 11, 241, 0, 0, 0, 31, 157, 0, 5, 7, 0, 11, 0, 5, 23, 113, 7, 0, 5, 229, 709, 41,
     0, 5, 0, 181, 13, 0, 5, 11, 0, 0, 0, 5, 31, 19, 31, 0, 0, 13, 11, 79, 0, 0, 7, 0, 151, 0,
     5, 167, 281, 7, 0, 5, 19, 11, 0, 0, 5, 0, 23, 17, 0, 5]⟩

private def present3301 : Row :=
  ⟨3301, 10003598762,
    [7, 0]⟩

private def present163 : Row :=
  ⟨163, 10061820190,
    [0, 0, 0, 0, 0, 5, 11, 71, 0, 0, 5, 17, 7, 0, 107, 5, 0, 0, 0, 7, 5, 31, 67, 0, 53, 5, 7, 0,
     0, 11, 0, 47, 103, 0, 103, 5, 109, 0, 0, 11, 5, 31, 0, 0]⟩

private def present127 : Row :=
  ⟨127, 10082367257,
    [0, 0, 0, 0, 0, 0, 0]⟩

private def present13 : Row :=
  ⟨13, 10773106360,
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def present7 : Row :=
  ⟨7, 12312121555,
    [0]⟩

def table : Bool → List Row
  | false =>
    [absent83311, absent43237, absent41983, absent26731, absent17041, absent16381, absent8521,
     absent8191, absent4261, absent3361, absent2131, absent1663, absent163, absent127, absent13,
     absent7]
  | true =>
    [present52813, present41983, present26731, present26407, present16381, present8191,
     present3361, present3301, present163, present127, present13, present7]

def gridData : Bool → List (List ℕ)
  | false =>
    [[0, 0, 0, 0],
     [0, 0, 0, 31],
     [0, 0, 7, 0],
     [0, 0, 0, 5],
     [0, 0, 0, 0],
     [0, 43, 0, 163],
     [0, 0, 103, 0],
     [0, 5, 0, 0],
     [0, 0, 7, 0],
     [0, 0, 0, 0],
     [23, 0, 17, 0],
     [0, 5, 0, 0],
     [0, 0, 0, 0],
     [0, 0, 0, 0],
     [7, 0, 0, 0],
     [0, 5, 0, 0],
     [0, 0, 0, 0],
     [0, 0, 0, 0],
     [0, 0, 0, 0],
     [0, 0, 0, 0],
     [7, 0, 0, 0],
     [0, 0, 0, 0]]
  | true =>
    [[0, 0, 0, 0],
     [0, 0, 0, 31],
     [0, 0, 7, 0],
     [0, 0, 0, 5],
     [0, 0, 0, 0],
     [0, 43, 0, 163],
     [0, 0, 103, 0],
     [0, 5, 0, 0],
     [0, 0, 7, 0],
     [0, 0, 0, 0],
     [23, 0, 17, 0],
     [0, 5, 0, 0],
     [0, 0, 0, 0],
     [0, 0, 0, 0],
     [7, 0, 0, 0],
     [0, 5, 0, 0],
     [0, 0, 0, 0],
     [0, 0, 0, 0],
     [0, 0, 0, 0],
     [0, 0, 0, 0],
     [7, 0, 0, 0],
     [0, 0, 0, 0]]

def forbidden : List ℕ :=
    [11, 17, 19, 23, 29, 31, 37, 43, 47, 53, 61, 67, 71, 73, 79, 97, 101, 103, 107, 109, 113,
     131, 139, 151, 157, 167, 173, 179, 181, 211, 229, 241, 251, 263, 269, 283, 307, 313, 337,
     367, 421, 541, 547, 607, 631, 643, 709, 751]

def pick (p : ℕ) : List Row → Option Row
  | [] => none
  | r::rs => if r.root = p then some r else pick p rs

theorem pick_mem {p : ℕ} {r : Row} {rs : List Row} (h : pick p rs = some r) :
    r ∈ rs ∧ r.root = p := by
  induction rs with
  | nil => simp [pick] at h
  | cons u us ih =>
    by_cases he : u.root = p
    · simp [pick,he] at h
      subst r
      exact ⟨List.mem_cons_self, he⟩
    · simp [pick,he] at h
      obtain ⟨hm,hr⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hm,hr⟩

def F (b : Bool) (p : ℕ) : ℚ :=
  match pick p (table b) with
  | some r => (r.num:ℚ)/10000000000
  | none => G p

def small : List ℕ := [2,3,5,7,13,41,127,163]

/-- The witness records either a proper factor of a composite candidate or
an absent prime dividing its successor. The other exclusions use fixed sources. -/
def bad (b : Bool) (p d : ℕ) : Bool := decide (
    p ≤ 1 ∨ p%3 ≠ 1 ∨ p=1303 ∨ p=103 ∨ (b=false ∧ p=3301) ∨
    (p≤801 ∧ p∉small) ∨ (2≤d ∧ d<p ∧ d∣p) ∨
    (d∈forbidden ∧ d∣p+1) ∨ 5∣p+1 ∨ (7∣p+1 ∧ p≠13) ∨
    (b=true ∧ p≠3301 ∧ (13∣p+1 ∨ 127∣p+1)) ∨ 127^2∣p+1)

theorem forbidden_ok {d : ℕ} (hd : d∈forbidden) : d.Prime ∧ d≤801 ∧ d∉small := by
  simp only [forbidden,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [small]

def childAt (r j : ℕ) : ℕ := 2*r*(3*j+1)-1

def tests (val : ℕ → ℕ → Bool) : ℕ → List ℕ → Bool
  | _, [] => true
  | j, d::ds => val j d && tests val (j+1) ds

theorem tests_sound {val : ℕ → ℕ → Bool} {j : ℕ} {ds : List ℕ}
    (h : tests val j ds=true) (k : ℕ) (hlo : j≤k) (hhi : k<j+ds.length) :
    ∃ d, val k d=true := by
  induction ds generalizing j with
  | nil => simp at hhi; omega
  | cons d ds ih =>
    obtain ⟨h0,hr⟩ := Bool.and_eq_true_iff.mp h
    simp only [List.length_cons] at hhi
    by_cases he : k=j
    · exact ⟨d, he ▸ h0⟩
    · exact ih hr (by omega) (by omega)

def rowOK (b : Bool) (r : Row) : Bool :=
  decide (2 ≤ childAt r.root r.witnesses.length ∧ A r.root ≤ F b r.root ∧
    F b r.root ≤ G r.root ∧ G (childAt r.root r.witnesses.length) * A r.root ≤ F b r.root) &&
  tests (fun j d => bad b (childAt r.root j) d ||
      decide (F b (childAt r.root j)*A r.root ≤ F b r.root)) 0 r.witnesses

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem checked_absent83311 : rowOK false absent83311 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem checked_absent43237 : rowOK false absent43237 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem checked_absent41983 : rowOK false absent41983 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem checked_absent26731 : rowOK false absent26731 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem checked_absent17041 : rowOK false absent17041 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem checked_absent16381 : rowOK false absent16381 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem checked_absent8521 : rowOK false absent8521 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem checked_absent8191 : rowOK false absent8191 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem checked_absent4261 : rowOK false absent4261 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem checked_absent3361 : rowOK false absent3361 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem checked_absent2131 : rowOK false absent2131 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem checked_absent1663 : rowOK false absent1663 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem checked_absent163 : rowOK false absent163 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem checked_absent127 : rowOK false absent127 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem checked_absent13 : rowOK false absent13 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem checked_absent7 : rowOK false absent7 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem checked_present52813 : rowOK true present52813 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem checked_present41983 : rowOK true present41983 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem checked_present26731 : rowOK true present26731 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem checked_present26407 : rowOK true present26407 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem checked_present16381 : rowOK true present16381 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem checked_present8191 : rowOK true present8191 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem checked_present3361 : rowOK true present3361 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem checked_present3301 : rowOK true present3301 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem checked_present163 : rowOK true present163 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem checked_present127 : rowOK true present127 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem checked_present13 : rowOK true present13 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem checked_present7 : rowOK true present7 = true := by
  decide +kernel

theorem checkedTable (b : Bool) : (table b).all (rowOK b) = true := by
  cases b
  · simp only [table, List.all_cons, checked_absent83311, checked_absent43237,
      checked_absent41983, checked_absent26731, checked_absent17041, checked_absent16381,
      checked_absent8521, checked_absent8191, checked_absent4261, checked_absent3361,
      checked_absent2131, checked_absent1663, checked_absent163, checked_absent127,
      checked_absent13, checked_absent7, List.all_nil, Bool.and_self]
  · simp only [table, List.all_cons, checked_present52813, checked_present41983,
      checked_present26731, checked_present26407, checked_present16381, checked_present8191,
      checked_present3361, checked_present3301, checked_present163, checked_present127,
      checked_present13, checked_present7, List.all_nil, Bool.and_self]



theorem profile (b : Bool) (p : ℕ) (hp : 2≤p) : A p ≤ F b p ∧ F b p ≤ G p := by
  cases he : pick p (table b) with
  | none => simp [F,he,A_le_G hp]
  | some r =>
    obtain ⟨hm,hr⟩ := pick_mem he
    have v := List.all_eq_true.mp (checkedTable b) r hm
    have z := of_decide_eq_true (Bool.and_eq_true_iff.mp v).1
    exact hr ▸ ⟨z.2.1,z.2.2.1⟩

theorem profile_edge {p r : ℕ} (b : Bool) (hr : 2≤r) (hp : r<p)
    (hd : r∣p+1) (hrOdd : Odd r) (hpOdd : Odd p)
    (hrRes : r%3=1) (hpRes : p%3=1) (safe : ∀ d, bad b p d=false) :
    F b p * A r ≤ F b r := by
  cases he : pick r (table b) with
  | none =>
    rw [show F b r=G r by simp [F,he]]
    exact (mul_le_mul_of_nonneg_right (profile b p (by omega)).2 (A_pos hr).le).trans
      (G_edge hr hp hd)
  | some row =>
    obtain ⟨hm,hrv⟩ := pick_mem he
    have v := List.all_eq_true.mp (checkedTable b) row hm
    obtain ⟨v₁,v₂⟩ := Bool.and_eq_true_iff.mp v
    have z := of_decide_eq_true v₁
    obtain ⟨s,hs⟩ := hd
    have hmod2 : s%2=0 := by
      have h := congrArg (fun x : ℕ => x%2) hs
      change (p+1)%2=(r*s)%2 at h
      rw [Nat.add_mod, Nat.mul_mod, Nat.odd_iff.mp hrOdd, Nat.odd_iff.mp hpOdd] at h
      omega
    have hmod3 : s%3=2 := by
      have h := congrArg (fun x : ℕ => x%3) hs
      change (p+1)%3=(r*s)%3 at h
      rw [Nat.add_mod, Nat.mul_mod,hrRes,hpRes] at h
      omega
    let j := s/6
    have hs' : s=2*(3*j+1) := by dsimp [j]; omega
    have heq : p=childAt r j := by
      unfold childAt
      have h : p+1=2*r*(3*j+1) := by rw [hs,hs']; ring
      omega
    by_cases hi : j<row.witnesses.length
    · obtain ⟨d,ok⟩ := tests_sound v₂ j (by omega) (by omega)
      rw [hrv,←heq,safe, Bool.false_or] at ok
      exact of_decide_eq_true ok
    · have lo : childAt row.root row.witnesses.length ≤ p := by
        rw [hrv,heq]
        unfold childAt
        exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (by omega)) _
      calc
        F b p * A r ≤ G (childAt row.root row.witnesses.length) * A r :=
          mul_le_mul_of_nonneg_right ((profile b p (by omega)).2.trans (G_anti z.1 lo)) (A_pos hr).le
        _ ≤ _ := hrv ▸ z.2.2.2

end Repeated41

namespace Repeated41

def nearFactor (b : Bool) (u : ℕ × ℕ) : ℚ :=
  let p := 2^(u.1+1)*41^u.2-1
  let d := ((gridData b).getD u.1 []).getD u.2 0
  if bad b p d then 1 else F b p

theorem nearFactor_one (b : Bool) (u : ℕ × ℕ) : 1 ≤ nearFactor b u := by
  let p := 2^(u.1+1)*41^u.2-1
  let d := ((gridData b).getD u.1 []).getD u.2 0
  change 1 ≤ if bad b p d then 1 else F b p
  by_cases hb : bad b p d = true
  · simp [hb]
  · have hp : 2≤p := by
      by_contra! hp
      exact hb (by simp [bad,show p≤1 by omega])
    simp [hb]
    exact (one_le_A hp).trans (profile b p hp).1

private def rootNumerators : Bool → List ℕ
  | false =>
    [1000299874000, 1006182019000, 1231870663400, 1000000000000, 1000037181633, 1000000000000,
     1007886160900, 1000000113355, 1000000056678, 1000024305640, 1000000014170, 1000000007085,
     1000184032506, 1000003051723, 1000000037195, 1000000018598, 1000015268321, 1000000190733,
     1000003910079, 1000000047684, 1000000023842, 1000000011921]
  | true =>
    [1000297813700, 1006182019000, 1231212155500, 1000000000000, 1000037181633, 1000000000000,
     1008236725700, 1000000113355, 1000000056678, 1000023920140, 1000000014170, 1000000007085,
     1000184032506, 1000003051723, 1000000037195, 1000000018598, 1000015268321, 1000000190733,
     1000003910079, 1000000047684, 1000000023842, 1000000011921]

private def prefixNumerators : Bool → List ℕ
  | false =>
    [1000000000000, 1000299874000, 1006483746827, 1239857800906, 1239857800906, 1239903900844,
     1239903900844, 1249681982507, 1249682124165, 1249682194995, 1249712569321, 1249712587030,
     1249712595885, 1249942583626, 1249946398105, 1249946444597, 1249946467844, 1249965552428,
     1249965790838, 1249970678303, 1249970737907, 1249970767709, 1249970782610]
  | true =>
    [1000000000000, 1000297813700, 1006481673790, 1239192471059, 1239192471059, 1239238546259,
     1239238546259, 1249445814242, 1249445955873, 1249446026690, 1249475913614, 1249475931320,
     1249475940173, 1249705884362, 1249709698119, 1249709744602, 1249709767845, 1249728848815,
     1249729087180, 1249733973720, 1249734033313, 1249734063110, 1249734078009]

private def rootUpper (b : Bool) (i : ℕ) : ℚ :=
  ((rootNumerators b).getD i 1000000000000 : ℕ)/ (1000000000000:ℚ)

private def prefixUpper (b : Bool) (i : ℕ) : ℚ :=
  ((prefixNumerators b).getD i 1000000000000 : ℕ)/ (1000000000000:ℚ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem cellAbsent0 :
    (∏ j∈Finset.range 4, nearFactor false (0,j)) ≤ rootUpper false 0 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem cellAbsent1 :
    (∏ j∈Finset.range 4, nearFactor false (1,j)) ≤ rootUpper false 1 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem cellAbsent2 :
    (∏ j∈Finset.range 4, nearFactor false (2,j)) ≤ rootUpper false 2 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem cellAbsent3 :
    (∏ j∈Finset.range 4, nearFactor false (3,j)) ≤ rootUpper false 3 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem cellAbsent4 :
    (∏ j∈Finset.range 4, nearFactor false (4,j)) ≤ rootUpper false 4 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem cellAbsent5 :
    (∏ j∈Finset.range 4, nearFactor false (5,j)) ≤ rootUpper false 5 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem cellAbsent6 :
    (∏ j∈Finset.range 4, nearFactor false (6,j)) ≤ rootUpper false 6 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem cellAbsent7 :
    (∏ j∈Finset.range 4, nearFactor false (7,j)) ≤ rootUpper false 7 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem cellAbsent8 :
    (∏ j∈Finset.range 4, nearFactor false (8,j)) ≤ rootUpper false 8 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem cellAbsent9 :
    (∏ j∈Finset.range 4, nearFactor false (9,j)) ≤ rootUpper false 9 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem cellAbsent10 :
    (∏ j∈Finset.range 4, nearFactor false (10,j)) ≤ rootUpper false 10 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem cellAbsent11 :
    (∏ j∈Finset.range 4, nearFactor false (11,j)) ≤ rootUpper false 11 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem cellAbsent12 :
    (∏ j∈Finset.range 4, nearFactor false (12,j)) ≤ rootUpper false 12 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem cellAbsent13 :
    (∏ j∈Finset.range 4, nearFactor false (13,j)) ≤ rootUpper false 13 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem cellAbsent14 :
    (∏ j∈Finset.range 4, nearFactor false (14,j)) ≤ rootUpper false 14 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem cellAbsent15 :
    (∏ j∈Finset.range 4, nearFactor false (15,j)) ≤ rootUpper false 15 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem cellAbsent16 :
    (∏ j∈Finset.range 4, nearFactor false (16,j)) ≤ rootUpper false 16 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem cellAbsent17 :
    (∏ j∈Finset.range 4, nearFactor false (17,j)) ≤ rootUpper false 17 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem cellAbsent18 :
    (∏ j∈Finset.range 4, nearFactor false (18,j)) ≤ rootUpper false 18 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem cellAbsent19 :
    (∏ j∈Finset.range 4, nearFactor false (19,j)) ≤ rootUpper false 19 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem cellAbsent20 :
    (∏ j∈Finset.range 4, nearFactor false (20,j)) ≤ rootUpper false 20 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem cellAbsent21 :
    (∏ j∈Finset.range 4, nearFactor false (21,j)) ≤ rootUpper false 21 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem cellPresent0 :
    (∏ j∈Finset.range 4, nearFactor true (0,j)) ≤ rootUpper true 0 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem cellPresent1 :
    (∏ j∈Finset.range 4, nearFactor true (1,j)) ≤ rootUpper true 1 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem cellPresent2 :
    (∏ j∈Finset.range 4, nearFactor true (2,j)) ≤ rootUpper true 2 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem cellPresent3 :
    (∏ j∈Finset.range 4, nearFactor true (3,j)) ≤ rootUpper true 3 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem cellPresent4 :
    (∏ j∈Finset.range 4, nearFactor true (4,j)) ≤ rootUpper true 4 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem cellPresent5 :
    (∏ j∈Finset.range 4, nearFactor true (5,j)) ≤ rootUpper true 5 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem cellPresent6 :
    (∏ j∈Finset.range 4, nearFactor true (6,j)) ≤ rootUpper true 6 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem cellPresent7 :
    (∏ j∈Finset.range 4, nearFactor true (7,j)) ≤ rootUpper true 7 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem cellPresent8 :
    (∏ j∈Finset.range 4, nearFactor true (8,j)) ≤ rootUpper true 8 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem cellPresent9 :
    (∏ j∈Finset.range 4, nearFactor true (9,j)) ≤ rootUpper true 9 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem cellPresent10 :
    (∏ j∈Finset.range 4, nearFactor true (10,j)) ≤ rootUpper true 10 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem cellPresent11 :
    (∏ j∈Finset.range 4, nearFactor true (11,j)) ≤ rootUpper true 11 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem cellPresent12 :
    (∏ j∈Finset.range 4, nearFactor true (12,j)) ≤ rootUpper true 12 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem cellPresent13 :
    (∏ j∈Finset.range 4, nearFactor true (13,j)) ≤ rootUpper true 13 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem cellPresent14 :
    (∏ j∈Finset.range 4, nearFactor true (14,j)) ≤ rootUpper true 14 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem cellPresent15 :
    (∏ j∈Finset.range 4, nearFactor true (15,j)) ≤ rootUpper true 15 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem cellPresent16 :
    (∏ j∈Finset.range 4, nearFactor true (16,j)) ≤ rootUpper true 16 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem cellPresent17 :
    (∏ j∈Finset.range 4, nearFactor true (17,j)) ≤ rootUpper true 17 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem cellPresent18 :
    (∏ j∈Finset.range 4, nearFactor true (18,j)) ≤ rootUpper true 18 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem cellPresent19 :
    (∏ j∈Finset.range 4, nearFactor true (19,j)) ≤ rootUpper true 19 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem cellPresent20 :
    (∏ j∈Finset.range 4, nearFactor true (20,j)) ≤ rootUpper true 20 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem cellPresent21 :
    (∏ j∈Finset.range 4, nearFactor true (21,j)) ≤ rootUpper true 21 := by
  decide +kernel

private theorem four_roots (b : Bool) (i : ℕ) (hi : i<22) :
    (∏ j∈Finset.range 4, nearFactor b (i,j)) ≤ rootUpper b i := by
  have hm : i∈([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] : List ℕ) := List.mem_range.mpr hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  cases b
  · rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cellAbsent0
    · exact cellAbsent1
    · exact cellAbsent2
    · exact cellAbsent3
    · exact cellAbsent4
    · exact cellAbsent5
    · exact cellAbsent6
    · exact cellAbsent7
    · exact cellAbsent8
    · exact cellAbsent9
    · exact cellAbsent10
    · exact cellAbsent11
    · exact cellAbsent12
    · exact cellAbsent13
    · exact cellAbsent14
    · exact cellAbsent15
    · exact cellAbsent16
    · exact cellAbsent17
    · exact cellAbsent18
    · exact cellAbsent19
    · exact cellAbsent20
    · exact cellAbsent21
  · rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cellPresent0
    · exact cellPresent1
    · exact cellPresent2
    · exact cellPresent3
    · exact cellPresent4
    · exact cellPresent5
    · exact cellPresent6
    · exact cellPresent7
    · exact cellPresent8
    · exact cellPresent9
    · exact cellPresent10
    · exact cellPresent11
    · exact cellPresent12
    · exact cellPresent13
    · exact cellPresent14
    · exact cellPresent15
    · exact cellPresent16
    · exact cellPresent17
    · exact cellPresent18
    · exact cellPresent19
    · exact cellPresent20
    · exact cellPresent21

private theorem prefixSteps (b : Bool) :
    (List.range 22).all (fun i => decide ((prefixNumerators b).getD i 1000000000000 *
      (rootNumerators b).getD i 1000000000000 ≤ (prefixNumerators b).getD (i+1) 1000000000000 * 1000000000000)) = true := by
  cases b <;> decide +kernel

private theorem prefix_step (b : Bool) (i : ℕ) (hi : i<22) :
    prefixUpper b i * rootUpper b i ≤ prefixUpper b (i+1) := by
  have h := of_decide_eq_true (List.all_eq_true.mp (prefixSteps b) i (List.mem_range.mpr hi))
  let x := (prefixNumerators b).getD i 1000000000000
  let y := (rootNumerators b).getD i 1000000000000
  let z := (prefixNumerators b).getD (i+1) 1000000000000
  change x*y≤z*1000000000000 at h
  have hq : (x:ℚ)*(y:ℚ)≤(z:ℚ)*1000000000000 := by exact_mod_cast h
  change ((x:ℚ)/1000000000000)*((y:ℚ)/1000000000000)≤(z:ℚ)/1000000000000
  linarith

theorem near_checked (b : Bool) :
    ∏ u ∈ (Finset.range 22) ×ˢ (Finset.range 4), nearFactor b u ≤ 1249971/1000000 := by
  have nonneg (i : ℕ) (hi : i<22) : 0≤rootUpper b i :=
    (Finset.prod_nonneg (fun j _ => zero_le_one.trans (nearFactor_one b (i,j)))).trans (four_roots b i hi)
  have prefixBound (k : ℕ) (hk : k≤22) : (∏ i∈Finset.range k,rootUpper b i)≤prefixUpper b k := by
    induction k with
    | zero => cases b <;> decide +kernel
    | succ k ih =>
      have kl : k<22 := by omega
      rw [Finset.prod_range_succ]
      exact (mul_le_mul_of_nonneg_right (ih (by omega)) (nonneg k kl)).trans
        (prefix_step b k kl)
  rw [Finset.prod_product]
  exact (Finset.prod_le_prod (fun i _ => Finset.prod_nonneg (fun j _ => zero_le_one.trans (nearFactor_one b (i,j))))
    (fun i hi => four_roots b i (Finset.mem_range.mp hi))).trans
    ((prefixBound 22 (by decide)).trans (by cases b <;> decide +kernel))



private theorem first_order (T : Finset ℕ) (f : ℕ → ℚ)
    (hf : ∀ p ∈ T, 0 ≤ f p ∧ f p ≤ 1) :
    1 - ∑ p ∈ T, f p ≤ ∏ p ∈ T, (1 - f p) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    have hfT (i) (hi : i ∈ T) := hf i (Finset.mem_insert_of_mem hi)
    have hfp := hf p (Finset.mem_insert_self p T)
    have hsum : 0 ≤ ∑ i ∈ T, f i := Finset.sum_nonneg (fun i hi => (hfT i hi).1)
    rw [Finset.sum_insert hp, Finset.prod_insert hp]
    exact (show 1 - (f p + ∑ i ∈ T, f i) ≤
      (1 - f p) * (1 - ∑ i ∈ T, f i) by nlinarith [mul_nonneg hfp.1 hsum]).trans
      (mul_le_mul_of_nonneg_left (ih hfT) (sub_nonneg.mpr hfp.2))

private def mass (u : ℕ × ℕ) : ℚ := (1/2)^u.1 * (1/41)^u.2 / 2500000

private theorem rectangle (m n : ℕ) :
    ∑ u ∈ (Finset.range m) ×ˢ (Finset.range n), mass u ≤ 1/1000000 := by
  have h (x : ℚ) (k : ℕ) (hx : 0 ≤ x) (hx' : x < 1) :
      (∑ i ∈ Finset.range k, x^i) ≤ 1/(1-x) := by
    apply (le_div_iff₀ (sub_pos.mpr hx')).2
    rw [geom_sum_mul_neg]
    linarith [pow_nonneg hx k]
  have hm := h (1/2) m (by norm_num) (by norm_num)
  have hn := h (1/41) n (by norm_num) (by norm_num)
  have hp := mul_le_mul hm hn
    (Finset.sum_nonneg (fun i hi => pow_nonneg (by norm_num : (0:ℚ) ≤ 1/41) i))
    (by norm_num)
  have eq : (∑ u ∈ (Finset.range m) ×ˢ (Finset.range n), mass u) =
      ((∑ i ∈ Finset.range m, (1/2:ℚ)^i) * ∑ j ∈ Finset.range n, (1/41:ℚ)^j) / 2500000 := by
    rw [Finset.sum_product, Finset.sum_mul]
    simp only [Finset.mul_sum, mass, Finset.sum_div]
  rw [eq]
  norm_num at hp ⊢
  linarith

/-- A shifted two-dimensional tail for roots whose successor is a product of powers of 2 and 41. -/
theorem tail (b : Bool) (T : Finset ℕ) (c : ℕ) (hc : 5000000≤c)
    (big : ∀ p∈T, 3≤p)
    (rep : ∀ p∈T, ∃ u : ℕ × ℕ, p+1=c*2^u.1*41^u.2) :
    (∏ p ∈ T, F b p) ≤ 1000000/999999 := by
  classical
  let idx (p : ℕ) := if hp : p∈T then (rep p hp).choose else (0,0)
  have index (p) (hp : p∈T) : p+1=c*2^(idx p).1*41^(idx p).2 := by
    simpa only [idx,dif_pos hp] using (rep p hp).choose_spec
  let f (p : ℕ) : ℚ := 2/((p:ℚ)+1)
  have weight (p) (hp : p∈T) : f p ≤ mass (idx p) := by
    have eq : (p:ℚ)+1=(c:ℚ)*2^(idx p).1*41^(idx p).2 := by exact_mod_cast index p hp
    have cc : (5000000:ℚ)≤c := by exact_mod_cast hc
    unfold f
    rw [eq]
    calc
      _ ≤ 2/(5000000*(2:ℚ)^(idx p).1*41^(idx p).2) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr)
      _ = mass (idx p) := by
        unfold mass
        simp only [one_div,inv_pow]
        field_simp
        <;> ring
  let m := T.sup (fun p => (idx p).1) + 1
  let n := T.sup (fun p => (idx p).2) + 1
  have sub : T.image idx ⊆ (Finset.range m) ×ˢ (Finset.range n) := by
    intro u hu
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=fun p => (idx p).1) hp)),
       Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=fun p => (idx p).2) hp))⟩
  have hs : (∑ p∈T, f p) ≤ 1/1000000 := calc
    _ ≤ ∑ p∈T, mass (idx p) := Finset.sum_le_sum weight
    _ = ∑ u∈T.image idx, mass u := by
      symm
      apply Finset.sum_image
      intro p hp r hr heq
      have h₁ := index p hp
      have h₂ := index r hr
      rw [heq] at h₁
      omega
    _ ≤ ∑ u∈(Finset.range m) ×ˢ (Finset.range n), mass u :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun u _ _ => by unfold mass; positivity)
    _ ≤ _ := rectangle m n
  have low := first_order T f (by
    intro p hp
    have h : (3:ℚ) ≤ p := by exact_mod_cast big p hp
    unfold f
    exact ⟨by positivity, (div_le_one (by linarith)).2 (by linarith)⟩)
  have hp : 999999/1000000≤∏ p∈T,(1-f p) := by linarith
  have hpos : 0<∏ p∈T,(1-f p) := (by norm_num : (0:ℚ)<999999/1000000).trans_le hp
  calc
    _ ≤ ∏ p∈T, G p := Finset.prod_le_prod
      (fun p h => ((one_le_A (by have := big p h; omega)).trans (profile b p (by have := big p h; omega)).1).trans' zero_le_one)
      (fun p h => (profile b p (by have := big p h; omega)).2)
    _ = ∏ p∈T,(1-f p)⁻¹ := by
      apply Finset.prod_congr rfl
      intro p h
      have hr : (3:ℚ) ≤ p := by exact_mod_cast big p h
      unfold f G
      field_simp
      ring
    _ = _ := Finset.prod_inv_distrib ..
    _ ≤ _ := by
      rw [← one_div,div_le_iff₀ hpos]
      linarith

theorem all_roots (b : Bool) (T : Finset ℕ)
    (big : ∀ p∈T, 3≤p) (safe : ∀ p∈T, ∀ d, bad b p d=false)
    (rep : ∀ p∈T, ∃ u : ℕ × ℕ, p+1=2^(u.1+1)*41^u.2) :
    (∏ p∈T, F b p) ≤ (1000000/999999)^2*(1249971/1000000) := by
  classical
  let idx (p : ℕ) := if hp : p∈T then (rep p hp).choose else (0,0)
  have index (p) (hp : p∈T) : p+1=2^((idx p).1+1)*41^(idx p).2 := by
    simpa [idx,hp] using (rep p hp).choose_spec
  let I := T.filter (fun p => 22≤(idx p).1)
  let K := T.filter (fun p => ¬22≤(idx p).1)
  let J := K.filter (fun p => 4≤(idx p).2)
  let N := K.filter (fun p => ¬4≤(idx p).2)
  have hK : K⊆T := Finset.filter_subset _ _
  have hI : I⊆T := Finset.filter_subset _ _
  have hN : N⊆T := (Finset.filter_subset _ _).trans hK
  have hJ : J⊆T := (Finset.filter_subset _ _).trans hK
  have bi := tail b I (2^23) (by decide) (fun p h => big p (hI h)) (by
    intro p hp
    have e := Finset.mem_filter.mp hp
    refine ⟨((idx p).1-22,(idx p).2),?_⟩
    have eq : (idx p).1+1=23+((idx p).1-22) := by omega
    simp only
    rw [index p (hI hp),eq,pow_add])
  have bj := tail b J (2*41^4) (by decide) (fun p h => big p (hJ h)) (by
    intro p hp
    have e := Finset.mem_filter.mp hp
    refine ⟨((idx p).1,(idx p).2-4),?_⟩
    have eq : (idx p).2=4+((idx p).2-4) := by omega
    calc
      _ = 2^((idx p).1+1)*41^(idx p).2 := index p (hJ hp)
      _ = _ := by
        rw [show 41^(idx p).2=(41:ℕ)^4*41^((idx p).2-4) by
          conv_lhs => rw [eq]
          rw [pow_add]]
        rw [pow_succ]
        ring)
  have inj : Set.InjOn idx (↑N : Set ℕ) := by
    intro p hp r hr heq
    have h₁ := index p (hN hp)
    have h₂ := index r (hN hr)
    rw [heq] at h₁
    omega
  have near : N.image idx ⊆ (Finset.range 22) ×ˢ (Finset.range 4) := by
    intro u hu
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hk,hy⟩ := Finset.mem_filter.mp hp
    have hx := (Finset.mem_filter.mp hk).2
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩
  have bn : (∏ p∈N,F b p) ≤ 1249971/1000000 := calc
    _ = ∏ p∈N,nearFactor b (idx p) := by
      apply Finset.prod_congr rfl
      intro p hp
      have eq : 2^((idx p).1+1)*41^(idx p).2-1=p := by have := index p (hN hp); omega
      simp [nearFactor,eq,safe p (hN hp)]
    _ = ∏ u∈N.image idx,nearFactor b u := (Finset.prod_image inj).symm
    _ ≤ ∏ u∈(Finset.range 22) ×ˢ (Finset.range 4), nearFactor b u :=
      Finset.prod_le_prod_of_subset_of_one_le near (fun u _ => zero_le_one.trans (nearFactor_one b u))
        (fun u _ _ => nearFactor_one b u)
    _ ≤ _ := near_checked b
  have nonneg (p : ℕ) (h : p∈T) : 0≤F b p :=
    zero_le_one.trans ((one_le_A (by have := big p h; omega)).trans (profile b p (by have := big p h; omega)).1)
  have n0 := Finset.prod_nonneg (fun p h => nonneg p (hN h))
  have j0 := Finset.prod_nonneg (fun p h => nonneg p (hJ h))
  have decomp : (∏ p∈I,F b p)*(∏ p∈J,F b p)*(∏ p∈N,F b p)=∏ p∈T,F b p := by
    rw [mul_assoc,show (∏ p∈J,F b p)*(∏ p∈N,F b p)=∏ p∈K,F b p from Finset.prod_filter_mul_prod_filter_not K _ _]
    exact Finset.prod_filter_mul_prod_filter_not T _ _
  rw [←decomp,pow_two]
  exact mul_le_mul (mul_le_mul bi bj j0 (by norm_num)) bn n0 (by norm_num)

end Repeated41

namespace Repeated41

theorem steps_down {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hr : r.Prime) (hr2 : r ≠ 2) (hd : r ∣ p+1) : r < p := by
  have hle := Nat.le_of_dvd (Nat.succ_pos p) hd
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two hp2
  obtain ⟨j,hj⟩ := hr.odd_of_ne_two hr2
  by_contra! hge
  have heq : r = p := by omega
  rw [heq] at hd
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl p)).mpr hd)

theorem charged_rep {p q : ℕ} (hp : p.Prime) (hp2 : p≠2)
    (hq : q.Prime) (hq2 : q≠2) (hd : q∣p+1)
    (hl : ∀ v : ℕ, v.Prime → v∣p+1 → v=2 ∨ v=q) :
    ∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ p + 1 = 2 ^ i * q ^ j := by
  have hd2 := even_iff_two_dvd.mp (hp.odd_of_ne_two hp2).add_one
  have hp0 : p+1≠0 := by omega
  have hs : (p+1).primeFactors = {2,q} := by
    ext v
    simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hv,hvd,_⟩
      exact hl v hv hvd
    · rintro (rfl|rfl)
      · exact ⟨Nat.prime_two,hd2,hp0⟩
      · exact ⟨hq,hd,hp0⟩
  refine ⟨(p+1).factorization 2,(p+1).factorization q,
    Nat.prime_two.factorization_pos_of_dvd hp0 hd2,hq.factorization_pos_of_dvd hp0 hd,?_⟩
  have ht := Nat.prod_primeFactors_pow_factorization hp0
  simpa [hs,Ne.symm hq2] using ht



theorem path_cap
    (S L : Finset ℕ) (A F : ℕ → ℚ) (f : ℕ → ℕ)
    (hL : L ⊆ S)
    (hA : ∀ p ∈ S, 0 < A p)
    (hAF : ∀ p ∈ S, A p ≤ F p)
    (hmem : ∀ p ∈ S \ L, f p ∈ S)
    (hinj : Set.InjOn f (↑(S \ L) : Set ℕ))
    (hstep : ∀ p ∈ S \ L, F p ≤ F (f p) / A (f p)) :
    (∏ p ∈ S, A p) ≤ ∏ p ∈ L, F p := by
  have hF (p : ℕ) (hp : p ∈ S) : 0 < F p := (hA p hp).trans_le (hAF p hp)
  have hD : ∀ p ∈ S \ L, 0 < F p :=
    fun p hp => hF p (Finset.mem_sdiff.mp hp).1
  have hI : (S \ L).image f ⊆ S := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact hmem p hp
  have hratio (p : ℕ) (hp : p ∈ S) : 1 ≤ F p / A p := by
    apply (le_div_iff₀ (hA p hp)).2
    simpa using hAF p hp
  have hprod : (∏ p ∈ S \ L, F p) ≤ (∏ p ∈ S, F p) / ∏ p ∈ S, A p := calc
    (∏ p ∈ S \ L, F p) ≤ ∏ p ∈ S \ L, F (f p) / A (f p) :=
      Finset.prod_le_prod (fun p hp => (hD p hp).le) hstep
    _ = ∏ q ∈ (S \ L).image f, F q / A q :=
      (Finset.prod_image (f := fun p => F p / A p) hinj).symm
    _ ≤ ∏ p ∈ S, F p / A p :=
      Finset.prod_le_prod_of_subset_of_one_le hI
        (fun p hp => zero_le_one.trans (hratio p (hI hp))) (fun p hp _ => hratio p hp)
    _ = _ := Finset.prod_div_distrib ..
  have hcancel := (le_div_iff₀ (Finset.prod_pos hA)).mp hprod
  rw [← Finset.prod_sdiff hL (f := F)] at hcancel
  exact le_of_mul_le_mul_left hcancel (Finset.prod_pos hD)


end Repeated41

namespace Repeated41

/-- Each excluded candidate contradicts either primality, the support barrier,
or an ordinary prime that already has a supplier. -/
theorem safe_of_suppliers (P : Finset ℕ) (h13 : 13∈P) (no1303 : 1303∉P)
    (hsmall : ∀ p∈P, p≤801 → p∈small)
    (child : ∀ c : ℕ, c.Prime → c≠2 → c≠41 → ∀ p∈P, c∣p+1 → c∈P)
    (lock5 : ∀ p∈P, ¬5∣p+1) (s127 : ∀ p∈P, ¬127*127∣p+1)
    (u7 : ∀ p∈P, ∀ r∈P, 7∣p+1 → 7∣r+1 → p=r)
    (u13 : ∀ p∈P, ∀ r∈P, 13∣p+1 → 13∣r+1 → p=r)
    (u127 : ∀ p∈P, ∀ r∈P, 127∣p+1 → 127∣r+1 → p=r)
    (p d : ℕ) (mem : p∈P) (pp : p.Prime) (pg : 3≤p) (residue : p%3=1) :
    bad (decide (3301∈P)) p d = false := by
  simp only [bad,decide_eq_false_iff_not]
  intro impossible
  rcases impossible with h|h|h|h|h|h|h|h|h|h|h|h
  · omega
  · exact h residue
  · exact no1303 (h ▸ mem)
  · subst p
    exact (by decide : 103∉small) (hsmall 103 mem (by decide))
  · exact h.1 (h.2 ▸ mem)
  · exact h.2 (hsmall p mem h.1)
  · exact h.2.1.ne ((Nat.dvd_prime_two_le pp h.1).mp h.2.2)
  · obtain ⟨dpr,db,ds⟩ := forbidden_ok h.1
    have d2 : d≠2 := by rintro rfl; exact ds (by decide)
    have d41 : d≠41 := by rintro rfl; exact ds (by decide)
    exact ds (hsmall d (child d dpr d2 d41 p mem h.2) db)
  · exact lock5 p mem h
  · exact h.2 (u7 p mem 13 h13 h.1 (by decide))
  · have hp33 : 3301∈P := of_decide_eq_true h.1
    rcases h.2.2 with hd|hd
    · exact h.2.1 (u13 p mem 3301 hp33 hd (by decide))
    · exact h.2.1 (u127 p mem 3301 hp33 hd (by decide))
  · exact s127 p mem (by simpa only [pow_two] using h)

/-- If 2 and 41 are the only prime divisors of the successor of an odd prime,
the exponent of 2 is positive. -/
theorem root_rep_of_sources {p : ℕ} (pp : p.Prime) (ne2 : p≠2) (pg : 3≤p)
    (source : ∀ t : ℕ, t.Prime → t∣p+1 → t=2 ∨ t=41) :
    ∃ u : ℕ × ℕ, p+1=2^(u.1+1)*41^u.2 := by
  by_cases hd : 41∣p+1
  · obtain ⟨i,j,hi,_,eq⟩ := charged_rep pp ne2 (by decide : Nat.Prime 41) (by decide) hd source
    refine ⟨(i-1,j),?_⟩
    change p+1=2^(i-1+1)*41^j
    rwa [Nat.sub_add_cancel hi]
  · let k := (p+1).primeFactorsList.length
    have eq : p+1=2^k := Nat.eq_prime_pow_of_unique_prime_dvd (n:=p+1) (p:=2)
      (Nat.succ_ne_zero p) fun {t} tp ht => (source t tp ht).resolve_right fun e => hd (e ▸ ht)
    have kpos : 1≤k := by
      by_contra! hk
      have : k=0 := by omega
      rw [this,pow_zero] at eq
      omega
    refine ⟨(k-1,0),?_⟩
    change p+1=2^(k-1+1)*41^0
    rwa [Nat.sub_add_cancel kpos,pow_zero,Nat.mul_one]

/-- An ordinary root has no supplier among the ordinary primes left after 3 and 5
are removed. Every prime divisor of its successor is therefore 2 or 41. -/
theorem support_root (P : Finset ℕ) (p : ℕ) (mem : p∈P) (pp : p.Prime) (ne2 : p≠2)
    (ne5 : p≠5) (has5 : 5∈P)
    (child : ∀ c : ℕ, c.Prime → c≠2 → c≠41 → ∀ p∈P, c∣p+1 → c∈P)
    (u3 : ∀ p∈P, ∀ r∈P, 3∣p+1 → 3∣r+1 → p=r)
    (lock5 : ∀ p∈P, ¬5∣p+1) (no : ∀ t∈(P.erase 3).erase 5, ¬t∣p+1) :
    ∃ u : ℕ × ℕ, p+1=2^(u.1+1)*41^u.2 := by
  have pg : 3≤p := by have := pp.two_le; omega
  apply root_rep_of_sources pp ne2 pg
  intro t tp hd
  by_cases h2 : t=2
  · exact Or.inl h2
  by_cases h41 : t=41
  · exact Or.inr h41
  have tm := child t tp h2 h41 p mem hd
  have nt5 : t≠5 := by rintro rfl; exact lock5 p mem hd
  have nt3 : t≠3 := by rintro rfl; exact ne5 (u3 p mem 5 has5 hd (by decide))
  exact False.elim (no t (Finset.mem_erase.mpr ⟨nt5,Finset.mem_erase.mpr ⟨nt3,tm⟩⟩) hd)

/-- Select a predecessor for each ordinary prime that has one. Uniqueness makes
this selection injective; the transition potentials cancel along each chain. -/
theorem ordinary_forest_cap (B : Finset ℕ) (b : Bool)
    (hP : ∀ p∈B, p.Prime ∧ p≠2) (residue : ∀ {p}, p∈B → p%3=1)
    (safe : ∀ p∈B, ∀ d, bad b p d=false)
    (represent : ∀ p∈B, (∀ t∈B, ¬t∣p+1) → ∃ u : ℕ × ℕ, p+1=2^(u.1+1)*41^u.2)
    (unique : ∀ c∈B, ∀ p∈B, ∀ r∈B, c∣p+1 → c∣r+1 → p=r) :
    (∏ p∈B,A p) ≤ (1000000/999999)^2*(1249971/1000000) := by
  classical
  have ge {p : ℕ} (hp : p∈B) : 3≤p := by
    have h := hP p hp
    have := h.1.two_le
    omega
  let L := B.filter (fun p => ∀ t∈B, ¬t∣p+1)
  have LS : L⊆B := Finset.filter_subset _ _
  have rep (p : ℕ) (hp : p∈L) : ∃ u : ℕ × ℕ, p+1=2^(u.1+1)*41^u.2 :=
    represent p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
  have hex (p : ℕ) (hp : p∈B\L) : ∃ t∈B,t∣p+1 := by
    obtain ⟨hm,nn⟩ := Finset.mem_sdiff.mp hp
    by_contra! empty
    exact nn (Finset.mem_filter.mpr ⟨hm,empty⟩)
  let pred (p : ℕ) := if h : p∈B\L then (hex p h).choose else 0
  have getpred (p : ℕ) (h : p∈B\L) : pred p∈B ∧ pred p∣p+1 := by
    simpa only [pred,dif_pos h] using (hex p h).choose_spec
  have cap : (∏ p∈B,A p) ≤ ∏ p∈L,F b p := by
    apply path_cap B L A (F b) pred LS (fun p hp => A_pos (hP p hp).1.two_le)
      (fun p hp => (profile b p (hP p hp).1.two_le).1) (fun p h => (getpred p h).1)
    · intro p hp r hr eq
      obtain ⟨ht,hd⟩ := getpred p hp
      exact unique (pred p) ht p (Finset.mem_sdiff.mp hp).1
        r (Finset.mem_sdiff.mp hr).1 hd (eq ▸ (getpred r hr).2)
    · intro p hp
      have pb := (Finset.mem_sdiff.mp hp).1
      obtain ⟨ht,hd⟩ := getpred p hp
      have rs := hP (pred p) ht
      have ps := hP p pb
      have down := steps_down ps.1 ps.2 rs.1 rs.2 hd
      exact (le_div_iff₀ (A_pos rs.1.two_le)).mpr
        (profile_edge b rs.1.two_le down hd (rs.1.odd_of_ne_two rs.2)
          (ps.1.odd_of_ne_two ps.2) (residue ht) (residue pb) (safe p pb))
  exact cap.trans (all_roots b L (fun p h => ge (LS h)) (fun p h => safe p (LS h)) rep)

/-- An ordinary prime supplies a factor to at most one successor. The binary
prime power supplies 5, and the square of 127 cannot divide an ordinary successor. -/
theorem ordinary_product_of_suppliers (P : Finset ℕ)
    (hP : ∀ p∈P, p.Prime ∧ p≠2) (h41 : 41∉P) (h13 : 13∈P) (no1303 : 1303∉P)
    (hsmall : ∀ p∈P, p≤801 → p∈small)
    (child : ∀ c : ℕ, c.Prime → c≠2 → c≠41 → ∀ p∈P, c∣p+1 → c∈P)
    (unique : ∀ c : ℕ, c.Prime → c≠2 → c≠41 → ∀ p∈P, ∀ r∈P, c∣p+1 → c∣r+1 → p=r)
    (has5 : 5∈P) (lock5 : ∀ p∈P, ¬5∣p+1) (s127 : ∀ p∈P, ¬127*127∣p+1) :
    (∏ p∈P,A p) ≤ (8/5)*((1000000/999999)^2*(1249971/1000000)) := by
  classical
  have has3 := child 3 (by decide) (by decide) (by decide) 5 has5 (by decide)
  have u3 := unique 3 (by decide) (by decide) (by decide)
  have u7 := unique 7 (by decide) (by decide) (by decide)
  have u13 := unique 13 (by decide) (by decide) (by decide)
  have u127 := unique 127 (by decide) (by decide) (by decide)
  let B := (P.erase 3).erase 5
  let b : Bool := decide (3301∈P)
  have splitMem {p : ℕ} (h : p∈B) : p≠5 ∧ p≠3 ∧ p∈P := by
    simpa [B,Finset.mem_erase, and_assoc] using h
  have hBS {p : ℕ} (h : p∈B) : p∈P := (splitMem h).2.2
  have ge {p : ℕ} (hp : p∈B) : 3≤p := by
    have h := hP p (hBS hp)
    have := h.1.two_le
    omega
  have residue {p : ℕ} (hp : p∈B) : p%3=1 := by
    obtain ⟨n5,n3,h⟩ := splitMem hp
    have nonzero : p%3≠0 := by
      intro hc
      exact n3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p h).1).mp (Nat.dvd_of_mod_eq_zero hc)).symm
    have ntwo : p%3≠2 := by
      intro hc
      exact n5 (u3 p h 5 has5 (by omega) (by decide))
    omega
  have safe (p : ℕ) (hp : p∈B) (d : ℕ) : bad b p d=false :=
    safe_of_suppliers P h13 no1303 hsmall child lock5 s127 u7 u13 u127 p d (hBS hp)
      (hP p (hBS hp)).1 (ge hp) (residue hp)
  have cap := ordinary_forest_cap B b (fun p h => hP p (hBS h)) residue safe
    (fun p h nod => support_root P p (hBS h) (hP p (hBS h)).1 (hP p (hBS h)).2
      (splitMem h).1 has5 child u3 lock5 nod)
    (fun c hc p hp r hr => unique c (hP c (hBS hc)).1 (hP c (hBS hc)).2
      (fun eq => h41 (eq ▸ hBS hc)) p (hBS hp) r (hBS hr))
  have m3 := Finset.mul_prod_erase P A has3
  have m5 := Finset.mul_prod_erase (P.erase 3) A (Finset.mem_erase.mpr ⟨by decide,has5⟩)
  rw [←m3,←m5]
  change A 3*(A 5*(∏ p∈B,A p)) ≤ _
  rw [←mul_assoc,show A 3*A 5=8/5 by norm_num [A]]
  exact mul_le_mul_of_nonneg_left cap (by norm_num)


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one five_dvd_two_pow_add_one prime_dvd_prime_pow)

theorem ordinary_product {a e : ℕ} (P : Finset ℕ)
    (hP : ∀ p∈P, p.Prime ∧ p≠2)
    (h41 : 41∉P)
    (E : (2^a+1)*(1+41^e)*(∏ p∈P,(p+1))=2^(a+1)*41^e*(∏ p∈P,p))
    (a4 : a%4=2) (h13 : 13∈P) (no1303 : 1303∉P)
    (hsmall : ∀ p∈P,p≤801 → p∈small) :
    (∏ p∈P,A p) ≤ (8/5)*((1000000/999999)^2*(1249971/1000000)) := by
  classical
  have nc : ∀ {c : ℕ}, c≠41 → c∉({41}:Finset ℕ) := fun h he => h (Finset.mem_singleton.mp he)
  obtain ⟨child,seed,unique,lock,_,nosq,_,_⟩ := facts hP
    (prime_dvd_prime_pow (e:=e) (by decide : Nat.Prime 41)) E
  have f5 := five_dvd_two_pow_add_one a4
  exact ordinary_product_of_suppliers P hP h41 h13 no1303 hsmall
    (fun c hc h2 h41 => child c hc h2 (nc h41))
    (fun c hc h2 h41 => unique c hc h2 (nc h41))
    (seed 5 (by decide) (by decide) (nc (by decide)) f5)
    (lock 5 (by decide) (by decide) (nc (by decide)) f5)
    (nosq 127 (by decide) (by decide) (nc (by decide)))

end Repeated41

namespace Repeated41

/-- The rational bounds in the two power factors and all the ordinary factors
are incompatible with the balance equation. -/
theorem balance_contradiction_18_3 {a e : ℕ} (P : Finset ℕ) (hP : ∀ p∈P, p.Prime)
    (E : (2^a+1)*(1+41^e)*(∏ p∈P,(p+1))=2^(a+1)*41^e*(∏ p∈P,p))
    (a18 : 18≤a) (e3 : 3≤e)
    (cap : (∏ p∈P,A p) ≤ (8/5)*((1000000/999999)^2*(1249971/1000000))) : False := by
  classical
  have hx : (262144:ℕ)≤2^a :=
    (by decide : (262144:ℕ)≤2^18).trans (Nat.pow_le_pow_right (by decide) a18)
  have hy : (68921:ℕ)≤41^e :=
    (by decide : (68921:ℕ)≤41^3).trans (Nat.pow_le_pow_right (by decide) e3)
  have x : (262144:ℚ)≤2^a := by exact_mod_cast hx
  have y : (68921:ℚ)≤41^e := by exact_mod_cast hy
  have bx : ((2:ℚ)^a+1)/2^a≤262145/262144 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have by' : (1+(41:ℚ)^e)/41^e≤68922/68921 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have num : ((2:ℚ)^a+1)*(1+(41:ℚ)^e)*(∏ p∈P,((p:ℚ)+1)) =
      (2:ℚ)^a*2*41^e*(∏ p∈P,(p:ℚ)) := by
    have qn := congrArg (fun v : ℕ => (v:ℚ)) E
    push_cast at qn
    simpa only [pow_succ] using qn
  have eq : ((2:ℚ)^a+1)/2^a * ((1+(41:ℚ)^e)/41^e) * (∏ p∈P,A p)=2 := by
    have hP0 : 0 < ∏ p∈P,(p:ℚ) := Finset.prod_pos fun p hp => by
      exact_mod_cast (hP p hp).pos
    have h2 : 0 < (2:ℚ)^a := by positivity
    have h41 : 0 < (41:ℚ)^e := by positivity
    simp only [A, Finset.prod_div_distrib]
    field_simp
    nlinarith only [num]
  have pp : 0≤∏ p∈P,A p := Finset.prod_nonneg (fun p hp => (A_pos (hP p hp).two_le).le)
  have hmax := mul_le_mul (mul_le_mul bx by' (by positivity) (by norm_num)) cap pp (by norm_num)
  rw [eq] at hmax
  norm_num at hmax


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- The prime-support barrier alone rules out this repeated-41 branch as soon as
the two exponents reach 18 and 3. -/
theorem no_unitary_with_repeated41 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=41)
    (a4 : padicValNat 2 n % 4 = 2) (a18 : 18≤padicValNat 2 n)
    (e3 : 3≤n.factorization 41) (d13 : 13∣n) (no1303 : ¬1303∣n)
    (smalln : ∀ p : ℕ, p.Prime → p≤801 → p∉small → ¬p∣n) : False := by
  classical
  let a := padicValNat 2 n
  let e := n.factorization 41
  have nz := hn.2.ne'
  obtain ⟨d41,simples⟩ := simple_of_unique_repeated nz unique
  have m41 : 41∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,d41,nz⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn m41 (by decide) simples
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({41}:Finset ℕ))
  change ∀ p∈P,p.Prime ∧ p≠2 at hP
  change (2^a+1)*(1+41^e)*(∏ p∈P,(p+1))=2^(a+1)*41^e*(∏ p∈P,p) at E
  have p41 : 41∉P := by simp [P]
  have h13 : 13∈P := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨by decide,d13,nz⟩⟩,by decide⟩
  have member {r : ℕ} (h : r∈P) : r∣n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1)
  have np : 1303∉P := fun h => no1303 (member h)
  have bound : ∀ p∈P,p≤801 → p∈small := by
    intro p hp le
    by_contra no
    exact smalln p (hP p hp).1 le no (member hp)
  have cap := ordinary_product P hP p41 E a4 h13 np bound
  exact balance_contradiction_18_3 P (fun p hp => (hP p hp).1) E a18 e3 cap

end Repeated41

#print axioms Repeated41.no_unitary_with_repeated41
