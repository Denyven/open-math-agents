import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1

/-!
A finite certificate for the {5,13} subtree of the exponent-seven search.
The certificate uses 300 arithmetic states. Each state gives rational
prices and proves that every ordinary successor occurs among its listed
children. Every asserted composite has a checked proper divisor.
The search and the price optimization are external to the proof.
-/

open Finset

namespace SevenCutoff

def ordinary (k j : ℕ) (U : Finset ℕ) : ℕ := 2^k*3^j*(∏f∈U,f)-1

abbrev Family := ℕ → ℕ → ℕ → ℕ → Finset ℕ → Prop

def Step (W : Family) (l b c D : ℕ) (X : Finset ℕ) : Prop :=
  let K := 3^(c+1)*(∏f∈X,f)
  2*K ≤ D ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ,
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧
  (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=ordinary 1 j U
   1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
  (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=ordinary k j U
   1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
   2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
   ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
  ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=ordinary k j U
   1 ≤ k.val → b<y → y<z → y.Prime → y∉({23,137,547}:Finset ℕ) →
   W l y (c-j.val) (D*2^k.val) (insert y (X \ U))


abbrev State := ℕ × ℕ × ℕ × Finset ℕ
def Forest : Family
  | 0 => fun _ _ _ _ => False
  | n+1 => fun b c D X => Step (fun _ => Forest n) n b c D X

def Composite (ds : List ℕ) (q : ℕ) : Prop :=
  q < 2 ∨ ∃ d∈ds, 1 < d ∧ d < q ∧ q%d = 0

instance (ds : List ℕ) (q : ℕ) : Decidable (Composite ds q) := by
  unfold Composite
  infer_instance

theorem prime_survives (ds : List ℕ) {q : ℕ} (hp : q.Prime) : ¬ Composite ds q := by
  rintro (hlt | ⟨d,_,hlo,hhi,hd⟩)
  · exact (not_lt_of_ge hp.two_le) hlt
  · rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero hd) with h|h <;> omega

def Local (ds : List ℕ) (b c D : ℕ) (X : Finset ℕ) (z H e : ℕ)
    (cost : ℕ→ℚ) (rate : ℚ) (kids : List State) : Prop :=
  let K := 3^(c+1)*(∏f∈X,f)
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q:=2^k.val-1
    q<z ∨ q∈({23,137,547}:Finset ℕ) ∨ Composite ds q) ∧
  (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=ordinary 1 j U
    1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → Composite ds q) ∧
  (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=ordinary k j U
    1 ≤ k.val → z ≤ q → q ≤ H → j.val≠0 ∨ U.Nonempty →
    2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f ∨ Composite ds q) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
    ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
  ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=ordinary k j U
    1 ≤ k.val → b<y → y<z → y∉({23,137,547}:Finset ℕ) →
    (y,c-j.val,D*2^k.val,insert y (X \ U)) ∈ kids ∨ Composite ds y

set_option synthInstance.maxSize 2048 in
instance (ds : List ℕ) (b c D : ℕ) (X : Finset ℕ) (z H e : ℕ)
    (cost : ℕ→ℚ) (rate : ℚ) (kids : List State) :
    Decidable (Local ds b c D X z H e cost rate kids) := by
  dsimp only [Local]
  infer_instance

theorem verified {l b c D z H e : ℕ} {X : Finset ℕ} (ds : List ℕ)
    (cost : ℕ→ℚ) (rate : ℚ) (kids : List State)
    (h : Local ds b c D X z H e cost rate kids)
    (next : ∀ s∈kids, Forest l s.1 s.2.1 s.2.2.1 s.2.2.2) :
    Forest (l+1) b c D X := by
  change Step Forest l b c D X
  obtain ⟨he,hH,hr,hbase,hprice,hm,hd,hfee,hgap,hkid⟩ := h
  right
  refine ⟨z,H,e,cost,rate,he,hH,hr,hbase,hprice,?_,?_,?_,hgap,?_⟩
  · intro k
    rcases hm k with ha|ha|ha
    · exact Or.inl ha
    · exact Or.inr (Or.inr ha)
    · exact Or.inr (Or.inl (fun hp => prime_survives ds hp ha))
  · dsimp only
    intro j U hU hj hlo hhi hmod hp
    exact prime_survives ds hp (hd j U hU hj hlo hhi hmod)
  · dsimp only
    intro k j U hU hk hlo hhi hp hordinary
    exact (hfee k j U hU hk hlo hhi hordinary).resolve_right (prime_survives ds hp)
  · dsimp only
    intro k j U hU hk hlo hhi hp hn
    exact next _ ((hkid k j U hU hk hlo hhi hn).resolve_right (prime_survives ds hp))

theorem enough {l b c D : ℕ} {X : Finset ℕ} (h : 2*(3^(c+1)*(∏f∈X,f)) ≤ D) :
    Forest (l+1) b c D X :=
  Or.inl h

private def divs : List ℕ := [3,5,7,11,17,13,19,31,41,29,23,37,149,83,71,47,181,43,269,227,89,233,59,223,127,53,263,311,109,131,331,271,139,503,179,1303,2111,79,3659,5821,3389,397,2609,1381,67,593,1051,3917,367,1171,61,6529,1483,20047,827,457,7247,359,467,9241,1129,577,25097,193,33773,13367,431,2351,6361]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node103 : Forest 22 2147477503 0 23384026197294446691258957323460528314494920687616 {47,274423,33548287,63926143,214306783,306151423,2147477503} := by
  apply verified (z := 2147477504) (H := 17572118290) (e := 31) divs
    (fun p => if p = 47 then (2/17572118289) else if p = 274423 then (2/17572118289) else if p = 33548287 then (2/17572118289) else if p = 63926143 then (1/4091273151) else if p = 214306783 then (2/17572118289) else if p = 306151423 then (2/17572118289) else if p = 2147477503 then (2/17572118289) else 0) (2/17572118289) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node102 : Forest 23 306151423 0 11417981541647679048466287755595961091061972992 {47,274423,1048573,33548287,63926143,214306783,306151423} := by
  apply verified (z := 2147477504) (H := 14868474918) (e := 31) divs
    (fun p => if p = 47 then (2/14868474917) else if p = 274423 then (2/14868474917) else if p = 1048573 then (2/14868474917) else if p = 33548287 then (2/14868474917) else if p = 63926143 then (1/4091273151) else if p = 214306783 then (2/14868474917) else if p = 306151423 then (2/14868474917) else 0) (2/14868474917) [(2147477503,0,23384026197294446691258957323460528314494920687616,{47,274423,33548287,63926143,214306783,306151423,2147477503})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node103

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node112 : Forest 23 306151423 0 11417981541647679048466287755595961091061972992 {47,1674271,2195383,16777183,33548287,63926143,306151423} := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node113 : Forest 23 2147483647 0 748288838313422294120286634350736906063837462003712 {47,9343,1674271,2195383,16777183,33548287,63926143,2147483647} := by
  apply verified (z := 2147483648) (H := 135387099120) (e := 56) divs
    (fun p => if p = 47 then (7778411101/12559584047877733407) else if p = 9343 then (2/135387099119) else if p = 1674271 then (2/135387099119) else if p = 2195383 then (2/135387099119) else if p = 16777183 then (2/135387099119) else if p = 33548287 then (2/135387099119) else if p = 63926143 then (1/4091273151) else if p = 2147483647 then (2/135387099119) else 0) (2/135387099119) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node123 : Forest 23 63926143 0 22300745198530623141535718272648361505980416 {1756483,2195383,16777183,26788351,33548287,63926143} := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node101 : Forest 24 214306783 0 348449143727040986586495598010130648530944 {47,9343,274423,1048573,33548287,63926143,214306783} := by
  apply verified (z := 306151424) (H := 7150921569) (e := 31) divs
    (fun p => if p = 47 then (1/3575460784) else if p = 9343 then (1/3575460784) else if p = 274423 then (1/3575460784) else if p = 1048573 then (1/1073738751) else if p = 33548287 then (1/3575460784) else if p = 63926143 then (1/3575460784) else if p = 214306783 then (1/3575460784) else 0) (1/3575460784) [(306151423,0,11417981541647679048466287755595961091061972992,{47,274423,1048573,33548287,63926143,214306783,306151423})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node102

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node111 : Forest 24 63926143 0 348449143727040986586495598010130648530944 {47,9343,1674271,2195383,16777183,33548287,63926143} := by
  apply verified (z := 2147483648) (H := 28596929655) (e := 56) divs
    (fun p => if p = 47 then (12721409626/22549468321735915227) else if p = 9343 then (1/14298464827) else if p = 1674271 then (1/14298464827) else if p = 2195383 then (1/14298464827) else if p = 16777183 then (1/14298464827) else if p = 33548287 then (1/14298464827) else if p = 63926143 then (1/4091273151) else 0) (1/14298464827) [(306151423,0,11417981541647679048466287755595961091061972992,{47,1674271,2195383,16777183,33548287,63926143,306151423}),(2147483647,0,748288838313422294120286634350736906063837462003712,{47,9343,1674271,2195383,16777183,33548287,63926143,2147483647})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node112
    · exact node113

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node122 : Forest 24 33548287 0 174224571863520493293247799005065324265472 {499423,1756483,2195383,16777183,26788351,33548287} := by
  apply verified (z := 63926144) (H := 5100505261) (e := 31) divs
    (fun p => if p = 499423 then (1/2550252630) else if p = 1756483 then (1/2550252630) else if p = 2195383 then (1/2550252630) else if p = 16777183 then (1/2550252630) else if p = 26788351 then (1/1714454463) else if p = 33548287 then (1/2550252630) else 0) (1/2550252630) [(63926143,0,22300745198530623141535718272648361505980416,{1756483,2195383,16777183,26788351,33548287,63926143})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node123

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node124 : Forest 24 63926143 0 10889035741470030830827987437816582766592 {16381,1756483,2195383,16777183,26788351,63926143} := by
  apply verified (z := 63926144) (H := 1817596165) (e := 31) divs
    (fun p => if p = 16381 then (1/908798082) else if p = 1756483 then (1/908798082) else if p = 2195383 then (1/908798082) else if p = 16777183 then (1/908798082) else if p = 26788351 then (1/908798082) else if p = 63926143 then (1/908798082) else 0) (1/908798082) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node100 : Forest 25 63926143 0 10889035741470030830827987437816582766592 {47,9343,274423,1048573,6697087,33548287,63926143} := by
  apply verified (z := 214306784) (H := 12318526402) (e := 31) divs
    (fun p => if p = 47 then (2/12318526401) else if p = 9343 then (1/153075711) else if p = 274423 then (2/12318526401) else if p = 1048573 then (1/1073738751) else if p = 6697087 then (2/12318526401) else if p = 33548287 then (2/12318526401) else if p = 63926143 then (1/4091273151) else 0) (2/12318526401) [(214306783,0,348449143727040986586495598010130648530944,{47,9343,274423,1048573,33548287,63926143,214306783})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node101

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node110 : Forest 25 33548287 0 2722258935367507707706996859454145691648 {47,9343,499423,1674271,2195383,16777183,33548287} := by
  apply verified (z := 63926144) (H := 2613749270) (e := 31) divs
    (fun p => if p = 47 then (2/2613749269) else if p = 9343 then (1/153075711) else if p = 499423 then (2/2613749269) else if p = 1674271 then (2/2613749269) else if p = 2195383 then (2/2613749269) else if p = 16777183 then (2/2613749269) else if p = 33548287 then (2/2613749269) else 0) (2/2613749269) [(63926143,0,348449143727040986586495598010130648530944,{47,9343,1674271,2195383,16777183,33548287,63926143})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node111

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node114 : Forest 25 63926143 0 170141183460469231731687303715884105728 {47,9343,16381,1674271,2195383,16777183,63926143} := by
  apply verified (z := 63926144) (H := 1433971547) (e := 31) divs
    (fun p => if p = 47 then (618437678/70657582071252435) else if p = 9343 then (1/153075711) else if p = 16381 then (1/716985773) else if p = 1674271 then (1/716985773) else if p = 2195383 then (1/716985773) else if p = 16777183 then (1/716985773) else if p = 63926143 then (1/716985773) else 0) (1/716985773) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node121 : Forest 25 26788351 0 85070591730234615865843651857942052864 {16381,499423,1756483,2195383,16777183,26788351} := by
  apply verified (z := 63926144) (H := 1062413037) (e := 31) divs
    (fun p => if p = 16381 then (1/531206518) else if p = 499423 then (1/531206518) else if p = 1756483 then (1/531206518) else if p = 2195383 then (1/531206518) else if p = 16777183 then (1/531206518) else if p = 26788351 then (1/531206518) else 0) (1/531206518) [(33548287,0,174224571863520493293247799005065324265472,{499423,1756483,2195383,16777183,26788351,33548287}),(63926143,0,10889035741470030830827987437816582766592,{16381,1756483,2195383,16777183,26788351,63926143})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node122
    · exact node124

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node125 : Forest 25 33548287 0 340282366920938463463374607431768211456 {52321,499423,1756483,2195383,16777183,33548287} := by
  apply verified (z := 33548288) (H := 2656511866) (e := 31) divs
    (fun p => if p = 52321 then (2/2656511865) else if p = 499423 then (1/31963071) else if p = 1756483 then (2/2656511865) else if p = 2195383 then (2/2656511865) else if p = 16777183 then (2/2656511865) else if p = 33548287 then (2/2656511865) else 0) (2/2656511865) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node127 : Forest 25 33548287 0 5444517870735015415413993718908291383296 {499423,524287,1756483,2195383,26788351,33548287} := by
  apply verified (z := 33548288) (H := 593057213) (e := 31) divs
    (fun p => if p = 499423 then (1/31963071) else if p = 524287 then (1/296528606) else if p = 1756483 then (1/296528606) else if p = 2195383 then (1/296528606) else if p = 26788351 then (1/296528606) else if p = 33548287 then (1/296528606) else 0) (1/296528606) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node99 : Forest 26 33548287 0 85070591730234615865843651857942052864 {47,9343,274423,499423,1048573,6697087,33548287} := by
  apply verified (z := 63926144) (H := 1691592283) (e := 31) divs
    (fun p => if p = 47 then (1/845796141) else if p = 9343 then (1/153075711) else if p = 274423 then (1/845796141) else if p = 499423 then (1/845796141) else if p = 1048573 then (1/845796141) else if p = 6697087 then (1/107153391) else if p = 33548287 then (1/845796141) else 0) (1/845796141) [(63926143,0,10889035741470030830827987437816582766592,{47,9343,274423,1048573,6697087,33548287,63926143})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node100

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node104 : Forest 26 63926143 0 5316911983139663491615228241121378304 {47,9343,16381,274423,1048573,6697087,63926143} := by
  apply verified (z := 63926144) (H := 1103837150) (e := 31) divs
    (fun p => if p = 47 then (906740959/108781048224181155) else if p = 9343 then (1/153075711) else if p = 16381 then (2/1103837149) else if p = 274423 then (2/1103837149) else if p = 1048573 then (2/1103837149) else if p = 6697087 then (1/107153391) else if p = 63926143 then (2/1103837149) else 0) (2/1103837149) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node108 : Forest 26 3079627 0 166153499473114484112975882535043072 {9343,499423,524287,1674271,2195383,3079627} := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node109 : Forest 26 16777183 0 1329227995784915872903807060280344576 {47,9343,16381,499423,1674271,2195383,16777183} := by
  apply verified (z := 63926144) (H := 956949452) (e := 31) divs
    (fun p => if p = 47 then (759853261/94305545407345845) else if p = 9343 then (1/153075711) else if p = 16381 then (2/956949451) else if p = 499423 then (2/956949451) else if p = 1674271 then (2/956949451) else if p = 2195383 then (2/956949451) else if p = 16777183 then (2/956949451) else 0) (2/956949451) [(33548287,0,2722258935367507707706996859454145691648,{47,9343,499423,1674271,2195383,16777183,33548287}),(63926143,0,170141183460469231731687303715884105728,{47,9343,16381,1674271,2195383,16777183,63926143})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node110
    · exact node114

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node115 : Forest 26 33548287 0 85070591730234615865843651857942052864 {47,9343,499423,524287,1674271,2195383,33548287} := by
  apply verified (z := 33548288) (H := 585774239) (e := 31) divs
    (fun p => if p = 47 then (1/292887119) else if p = 9343 then (1/153075711) else if p = 499423 then (1/31963071) else if p = 524287 then (1/292887119) else if p = 1674271 then (1/292887119) else if p = 2195383 then (1/292887119) else if p = 33548287 then (1/292887119) else 0) (1/292887119) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node119 : Forest 26 6697087 0 664613997892457936451903530140172288 {16381,499423,524287,1756483,2195383,6697087} := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node120 : Forest 26 16777183 0 166153499473114484112975882535043072 {16381,52321,499423,1756483,2195383,16777183} := by
  apply verified (z := 33548288) (H := 533477043) (e := 31) divs
    (fun p => if p = 16381 then (1/266738521) else if p = 52321 then (1/266738521) else if p = 499423 then (1/31963071) else if p = 1756483 then (1/266738521) else if p = 2195383 then (1/266738521) else if p = 16777183 then (1/266738521) else 0) (1/266738521) [(26788351,0,85070591730234615865843651857942052864,{16381,499423,1756483,2195383,16777183,26788351}),(33548287,0,340282366920938463463374607431768211456,{52321,499423,1756483,2195383,16777183,33548287})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node121
    · exact node125

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node126 : Forest 26 26788351 0 2658455991569831745807614120560689152 {16381,499423,524287,1756483,2195383,26788351} := by
  apply verified (z := 33548288) (H := 411290346) (e := 31) divs
    (fun p => if p = 16381 then (2/411290345) else if p = 499423 then (1/31963071) else if p = 524287 then (2/411290345) else if p = 1756483 then (2/411290345) else if p = 2195383 then (2/411290345) else if p = 26788351 then (2/411290345) else 0) (2/411290345) [(33548287,0,5444517870735015415413993718908291383296,{499423,524287,1756483,2195383,26788351,33548287})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node127

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node131 : Forest 26 6697087 0 664613997892457936451903530140172288 {9343,499423,524287,2195383,3079627,6697087} := by
  apply verified (z := 6697088) (H := 174010928) (e := 31) divs
    (fun p => if p = 9343 then (2/174010927) else if p = 499423 then (1/31963071) else if p = 524287 then (1/8388591) else if p = 2195383 then (2/174010927) else if p = 3079627 then (2/174010927) else if p = 6697087 then (2/174010927) else 0) (2/174010927) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node140 : Forest 26 2195383 0 42535295865117307932921825928971026432 {9343,15607,16381,770047,1048573,1674271,2195383} := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node146 : Forest 26 2195383 0 10384593717069655257060992658440192 {15607,16381,1048573,1674271,1756483,2195383} := by
  apply verified (z := 2195384) (H := 68266170) (e := 31) divs
    (fun p => if p = 15607 then (2/68266169) else if p = 16381 then (1/16774143) else if p = 1048573 then (2/68266169) else if p = 1674271 then (2/68266169) else if p = 1756483 then (2/68266169) else if p = 2195383 then (2/68266169) else 0) (2/68266169) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node33 : Forest 27 33548287 0 340282366920938463463374607431768211456 {13183,499423,1756483,8713087,16777183,33548287} := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node34 : Forest 27 63926143 0 21267647932558653966460912964485513216 {13183,16381,1756483,8713087,16777183,63926143} := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node36 : Forest 27 63926143 0 1361129467683753853853498429727072845824 {13183,524287,1756483,8713087,33548287,63926143} := by
  apply verified (z := 63926144) (H := 2073076452) (e := 31) divs
    (fun p => if p = 13183 then (2/2073076451) else if p = 524287 then (2/2073076451) else if p = 1756483 then (2/2073076451) else if p = 8713087 then (2/2073076451) else if p = 33548287 then (2/2073076451) else if p = 63926143 then (2/2073076451) else 0) (2/2073076451) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node52 : Forest 27 306151423 0 22300745198530623141535718272648361505980416 {13183,15607,770047,1048573,2178271,33548287,306151423} := by
  apply verified (z := 306151424) (H := 6724265494) (e := 31) divs
    (fun p => if p = 13183 then (2/6724265493) else if p = 15607 then (2/6724265493) else if p = 770047 then (2/6724265493) else if p = 1048573 then (1/1073738751) else if p = 2178271 then (1/2230549503) else if p = 33548287 then (2/6724265493) else if p = 306151423 then (2/6724265493) else 0) (2/6724265493) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node86 : Forest 27 33548287 0 5316911983139663491615228241121378304 {15607,34303,1756483,4194271,6697087,33548287} := by
  apply verified (z := 33548288) (H := 413320240) (e := 31) divs
    (fun p => if p = 15607 then (2/413320239) else if p = 34303 then (2/413320239) else if p = 1756483 then (2/413320239) else if p = 4194271 then (1/16777083) else if p = 6697087 then (1/107153391) else if p = 33548287 then (2/413320239) else 0) (2/413320239) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node94 : Forest 27 1674271 0 10384593717069655257060992658440192 {47,9343,16381,274423,499423,1048573,1674271} := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node95 : Forest 27 1756483 0 1298074214633706907132624082305024 {16381,52321,274423,499423,1048573,1756483} := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node96 : Forest 27 2195383 0 2596148429267413814265248164610048 {47,9343,16381,52321,499423,1048573,2195383} := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node97 : Forest 27 3079627 0 1298074214633706907132624082305024 {9343,52321,274423,499423,1048573,3079627} := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node98 : Forest 27 6697087 0 41538374868278621028243970633760768 {47,9343,16381,274423,499423,1048573,6697087} := by
  apply verified (z := 63926144) (H := 797731826) (e := 31) divs
    (fun p => if p = 47 then (120127127/15722990334924675) else if p = 9343 then (1/153075711) else if p = 16381 then (2/797731825) else if p = 274423 then (2/797731825) else if p = 499423 then (2/797731825) else if p = 1048573 then (2/797731825) else if p = 6697087 then (1/107153391) else 0) (2/797731825) [(33548287,0,85070591730234615865843651857942052864,{47,9343,274423,499423,1048573,6697087,33548287}),(63926143,0,5316911983139663491615228241121378304,{47,9343,16381,274423,1048573,6697087,63926143})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node99
    · exact node104

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node106 : Forest 27 1756483 0 20769187434139310514121985316880384 {16381,274423,499423,524287,1674271,1756483} := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node107 : Forest 27 2195383 0 41538374868278621028243970633760768 {47,9343,16381,499423,524287,1674271,2195383} := by
  apply verified (z := 33548288) (H := 422023303) (e := 31) divs
    (fun p => if p = 47 then (37487852/6931598742951615) else if p = 9343 then (1/153075711) else if p = 16381 then (1/211011651) else if p = 499423 then (1/31963071) else if p = 524287 then (1/211011651) else if p = 1674271 then (1/211011651) else if p = 2195383 then (1/211011651) else 0) (1/211011651) [(3079627,0,166153499473114484112975882535043072,{9343,499423,524287,1674271,2195383,3079627}),(16777183,0,1329227995784915872903807060280344576,{47,9343,16381,499423,1674271,2195383,16777183}),(33548287,0,85070591730234615865843651857942052864,{47,9343,499423,524287,1674271,2195383,33548287})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact node108
    · exact node109
    · exact node115

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node116 : Forest 27 3079627 0 20769187434139310514121985316880384 {9343,274423,499423,524287,1674271,3079627} := by
  apply verified (z := 3079628) (H := 505442251) (e := 31) divs
    (fun p => if p = 9343 then (1/153075711) else if p = 274423 then (1/252721125) else if p = 499423 then (1/31963071) else if p = 524287 then (1/8388591) else if p = 1674271 then (1/252721125) else if p = 3079627 then (1/252721125) else 0) (1/252721125) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node118 : Forest 27 2195383 0 5192296858534827628530496329220096 {16381,52321,499423,524287,1756483,2195383} := by
  apply verified (z := 26788352) (H := 297210935) (e := 31) divs
    (fun p => if p = 16381 then (1/16774143) else if p = 52321 then (1/148605467) else if p = 499423 then (1/31963071) else if p = 524287 then (1/148605467) else if p = 1756483 then (1/148605467) else if p = 2195383 then (1/148605467) else 0) (1/148605467) [(6697087,0,664613997892457936451903530140172288,{16381,499423,524287,1756483,2195383,6697087}),(16777183,0,166153499473114484112975882535043072,{16381,52321,499423,1756483,2195383,16777183}),(26788351,0,2658455991569831745807614120560689152,{16381,499423,524287,1756483,2195383,26788351})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact node119
    · exact node120
    · exact node126

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node128 : Forest 27 6697087 0 83076749736557242056487941267521536 {16381,274423,499423,524287,1756483,6697087} := by
  apply verified (z := 6697088) (H := 90750875) (e := 31) divs
    (fun p => if p = 16381 then (1/16774143) else if p = 274423 then (1/45375437) else if p = 499423 then (1/31963071) else if p = 524287 then (1/8388591) else if p = 1756483 then (1/45375437) else if p = 6697087 then (1/45375437) else 0) (1/45375437) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node130 : Forest 27 3079627 0 5192296858534827628530496329220096 {9343,52321,499423,524287,2195383,3079627} := by
  apply verified (z := 6697088) (H := 105488233) (e := 31) divs
    (fun p => if p = 9343 then (1/52744116) else if p = 52321 then (1/13394175) else if p = 499423 then (1/31963071) else if p = 524287 then (1/8388591) else if p = 2195383 then (1/52744116) else if p = 3079627 then (1/52744116) else 0) (1/52744116) [(6697087,0,664613997892457936451903530140172288,{9343,499423,524287,2195383,3079627,6697087})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node131

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node139 : Forest 27 1674271 0 5316911983139663491615228241121378304 {9343,15607,16381,274423,770047,1048573,1674271} := by
  apply verified (z := 2195384) (H := 144165477) (e := 31) divs
    (fun p => if p = 9343 then (1/72082738) else if p = 15607 then (1/72082738) else if p = 16381 then (1/16774143) else if p = 274423 then (1/72082738) else if p = 770047 then (1/72082738) else if p = 1048573 then (1/72082738) else if p = 1674271 then (1/72082738) else 0) (1/72082738) [(2195383,0,42535295865117307932921825928971026432,{9343,15607,16381,770047,1048573,1674271,2195383})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node140

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node141 : Forest 27 2195383 0 1329227995784915872903807060280344576 {9343,15607,16381,52321,770047,1048573,2195383} := by
  apply verified (z := 2195384) (H := 793100618) (e := 31) divs
    (fun p => if p = 9343 then (1/153075711) else if p = 15607 then (2/793100617) else if p = 16381 then (1/16774143) else if p = 52321 then (1/3348543) else if p = 770047 then (2/793100617) else if p = 1048573 then (2/793100617) else if p = 2195383 then (2/793100617) else 0) (2/793100617) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node145 : Forest 27 1756483 0 1298074214633706907132624082305024 {15607,16381,274423,1048573,1674271,1756483} := by
  apply verified (z := 2195384) (H := 38408259) (e := 31) divs
    (fun p => if p = 15607 then (1/19204129) else if p = 16381 then (1/16774143) else if p = 274423 then (1/19204129) else if p = 1048573 then (1/19204129) else if p = 1674271 then (1/19204129) else if p = 1756483 then (1/19204129) else 0) (1/19204129) [(2195383,0,10384593717069655257060992658440192,{15607,16381,1048573,1674271,1756483,2195383})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node146

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node147 : Forest 27 2195383 0 2596148429267413814265248164610048 {47,9343,15607,16381,1048573,1674271,2195383} := by
  apply verified (z := 2195384) (H := 38952251) (e := 31) divs
    (fun p => if p = 47 then (5078110/8609681151753) else if p = 9343 then (1/19476125) else if p = 15607 then (1/19476125) else if p = 16381 then (1/16774143) else if p = 1048573 then (1/19476125) else if p = 1674271 then (1/19476125) else if p = 2195383 then (1/19476125) else 0) (1/19476125) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node163 : Forest 27 1048573 0 1329227995784915872903807060280344576 {9343,16381,52321,131071,403063,499423,1048573} := by
  apply verified (z := 1048574) (H := 14787644) (e := 31) divs
    (fun p => if p = 9343 then (2/14787643) else if p = 16381 then (2/14787643) else if p = 52321 then (1/837135) else if p = 131071 then (1/2097135) else if p = 403063 then (2/14787643) else if p = 499423 then (2/14787643) else if p = 1048573 then (2/14787643) else 0) (2/14787643) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node32 : Forest 28 16777183 0 166153499473114484112975882535043072 {13183,16381,499423,1756483,8713087,16777183} := by
  apply verified (z := 63926144) (H := 23341453326) (e := 31) divs
    (fun p => if p = 13183 then (2/23341453325) else if p = 16381 then (2/23341453325) else if p = 499423 then (2/23341453325) else if p = 1756483 then (2/23341453325) else if p = 8713087 then (2/23341453325) else if p = 16777183 then (2/23341453325) else 0) (2/23341453325) [(33548287,0,340282366920938463463374607431768211456,{13183,499423,1756483,8713087,16777183,33548287}),(63926143,0,21267647932558653966460912964485513216,{13183,16381,1756483,8713087,16777183,63926143})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node33
    · exact node34

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node35 : Forest 28 33548287 0 10633823966279326983230456482242756608 {13183,499423,524287,1756483,8713087,33548287} := by
  apply verified (z := 63926144) (H := 1144883689) (e := 31) divs
    (fun p => if p = 13183 then (1/572441844) else if p = 499423 then (1/572441844) else if p = 524287 then (1/572441844) else if p = 1756483 then (1/572441844) else if p = 8713087 then (1/572441844) else if p = 33548287 then (1/572441844) else 0) (1/572441844) [(63926143,0,1361129467683753853853498429727072845824,{13183,524287,1756483,8713087,33548287,63926143})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node36

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node43 : Forest 28 16777183 0 166153499473114484112975882535043072 {9343,16381,499423,2478403,8713087,16777183} := by
  apply verified (z := 16777184) (H := 233952568) (e := 31) divs
    (fun p => if p = 9343 then (2/233952567) else if p = 16381 then (1/16774143) else if p = 499423 then (1/31963071) else if p = 2478403 then (2/233952567) else if p = 8713087 then (2/233952567) else if p = 16777183 then (2/233952567) else 0) (2/233952567) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node51 : Forest 28 33548287 0 680564733841876926926749214863536422912 {9343,13183,15607,770047,1048573,2178271,33548287} := by
  apply verified (z := 306151424) (H := 4518735485) (e := 31) divs
    (fun p => if p = 9343 then (1676102939/1317809680942184826) else if p = 13183 then (1/2259367742) else if p = 15607 then (1/2259367742) else if p = 770047 then (1/2259367742) else if p = 1048573 then (1/1073738751) else if p = 2178271 then (1/2230549503) else if p = 33548287 then (1/2259367742) else 0) (1/2259367742) [(306151423,0,22300745198530623141535718272648361505980416,{13183,15607,770047,1048573,2178271,33548287,306151423})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node52

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node81 : Forest 28 4194271 0 649037107316853453566312041152512 {9343,15607,34303,1674271,3079627,4194271} := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node85 : Forest 28 6697087 0 2596148429267413814265248164610048 {15607,16381,34303,1756483,4194271,6697087} := by
  apply verified (z := 33548288) (H := 315993115) (e := 31) divs
    (fun p => if p = 15607 then (1/157996557) else if p = 16381 then (1/157996557) else if p = 34303 then (1/157996557) else if p = 1756483 then (1/157996557) else if p = 4194271 then (1/16777083) else if p = 6697087 then (1/107153391) else 0) (1/157996557) [(33548287,0,5316911983139663491615228241121378304,{15607,34303,1756483,4194271,6697087,33548287})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node86

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node92 : Forest 28 770047 0 2658455991569831745807614120560689152 {9343,16381,52321,274423,499423,524287,770047} := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node93 : Forest 28 1048573 0 324518553658426726783156020576256 {47,9343,16381,52321,274423,499423,1048573} := by
  apply verified (z := 6697088) (H := 1749878618) (e := 31) divs
    (fun p => if p = 47 then (2/1749878617) else if p = 9343 then (1/153075711) else if p = 16381 then (1/16774143) else if p = 52321 then (1/13394175) else if p = 274423 then (2/1749878617) else if p = 499423 then (1/31963071) else if p = 1048573 then (2/1749878617) else 0) (2/1749878617) [(1674271,0,10384593717069655257060992658440192,{47,9343,16381,274423,499423,1048573,1674271}),(1756483,0,1298074214633706907132624082305024,{16381,52321,274423,499423,1048573,1756483}),(2195383,0,2596148429267413814265248164610048,{47,9343,16381,52321,499423,1048573,2195383}),(3079627,0,1298074214633706907132624082305024,{9343,52321,274423,499423,1048573,3079627}),(6697087,0,41538374868278621028243970633760768,{47,9343,16381,274423,499423,1048573,6697087})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact node94
    · exact node95
    · exact node96
    · exact node97
    · exact node98

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node105 : Forest 28 1674271 0 5192296858534827628530496329220096 {47,9343,16381,274423,499423,524287,1674271} := by
  apply verified (z := 3079628) (H := 80052613) (e := 31) divs
    (fun p => if p = 47 then (1/40026306) else if p = 9343 then (1/40026306) else if p = 16381 then (1/16774143) else if p = 274423 then (1/40026306) else if p = 499423 then (1/31963071) else if p = 524287 then (1/8388591) else if p = 1674271 then (1/40026306) else 0) (1/40026306) [(1756483,0,20769187434139310514121985316880384,{16381,274423,499423,524287,1674271,1756483}),(2195383,0,41538374868278621028243970633760768,{47,9343,16381,499423,524287,1674271,2195383}),(3079627,0,20769187434139310514121985316880384,{9343,274423,499423,524287,1674271,3079627})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact node106
    · exact node107
    · exact node116

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node117 : Forest 28 1756483 0 649037107316853453566312041152512 {16381,52321,274423,499423,524287,1756483} := by
  apply verified (z := 6697088) (H := 67786768) (e := 31) divs
    (fun p => if p = 16381 then (1/16774143) else if p = 52321 then (1/13394175) else if p = 274423 then (2/67786767) else if p = 499423 then (1/31963071) else if p = 524287 then (1/8388591) else if p = 1756483 then (2/67786767) else 0) (2/67786767) [(2195383,0,5192296858534827628530496329220096,{16381,52321,499423,524287,1756483,2195383}),(6697087,0,83076749736557242056487941267521536,{16381,274423,499423,524287,1756483,6697087})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node118
    · exact node128

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node129 : Forest 28 2195383 0 1298074214633706907132624082305024 {47,9343,16381,52321,499423,524287,2195383} := by
  apply verified (z := 3079628) (H := 63929206) (e := 31) divs
    (fun p => if p = 47 then (2/63929205) else if p = 9343 then (2/63929205) else if p = 16381 then (1/16774143) else if p = 52321 then (1/3348543) else if p = 499423 then (1/31963071) else if p = 524287 then (1/8388591) else if p = 2195383 then (2/63929205) else 0) (2/63929205) [(3079627,0,5192296858534827628530496329220096,{9343,52321,499423,524287,2195383,3079627})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node130

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node132 : Forest 28 3079627 0 649037107316853453566312041152512 {9343,52321,274423,499423,524287,3079627} := by
  apply verified (z := 3079628) (H := 47921971) (e := 31) divs
    (fun p => if p = 9343 then (1/23960985) else if p = 52321 then (1/3348543) else if p = 274423 then (1/23960985) else if p = 499423 then (1/23960985) else if p = 524287 then (1/8388591) else if p = 3079627 then (1/23960985) else 0) (1/23960985) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node134 : Forest 28 1674271 0 162259276829213363391578010288128 {9343,16381,274423,499423,770047,1674271} := by
  apply verified (z := 1674272) (H := 102488853) (e := 31) divs
    (fun p => if p = 9343 then (1/51244426) else if p = 16381 then (1/16774143) else if p = 274423 then (1/1097691) else if p = 499423 then (1/31963071) else if p = 770047 then (1/51244426) else if p = 1674271 then (1/51244426) else 0) (1/51244426) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node138 : Forest 28 1048573 0 166153499473114484112975882535043072 {9343,15607,16381,52321,274423,770047,1048573} := by
  apply verified (z := 2195384) (H := 49482325) (e := 31) divs
    (fun p => if p = 9343 then (1/24741162) else if p = 15607 then (1/24741162) else if p = 16381 then (1/16774143) else if p = 52321 then (1/3348543) else if p = 274423 then (1/24741162) else if p = 770047 then (1/24741162) else if p = 1048573 then (1/24741162) else 0) (1/24741162) [(1674271,0,5316911983139663491615228241121378304,{9343,15607,16381,274423,770047,1048573,1674271}),(2195383,0,1329227995784915872903807060280344576,{9343,15607,16381,52321,770047,1048573,2195383})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node139
    · exact node141

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node142 : Forest 28 1674271 0 2658455991569831745807614120560689152 {9343,15607,16381,274423,524287,770047,1674271} := by
  apply verified (z := 1674272) (H := 106650476) (e := 31) divs
    (fun p => if p = 9343 then (2/106650475) else if p = 15607 then (2/106650475) else if p = 16381 then (1/16774143) else if p = 274423 then (1/1097691) else if p = 524287 then (1/8388591) else if p = 770047 then (2/106650475) else if p = 1674271 then (2/106650475) else 0) (2/106650475) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node144 : Forest 28 1674271 0 324518553658426726783156020576256 {47,9343,15607,16381,274423,1048573,1674271} := by
  apply verified (z := 2195384) (H := 27937102) (e := 31) divs
    (fun p => if p = 47 then (8285825/14339303767371) else if p = 9343 then (2/27937101) else if p = 15607 then (2/27937101) else if p = 16381 then (2/27937101) else if p = 274423 then (2/27937101) else if p = 1048573 then (2/27937101) else if p = 1674271 then (2/27937101) else 0) (2/27937101) [(1756483,0,1298074214633706907132624082305024,{15607,16381,274423,1048573,1674271,1756483}),(2195383,0,2596148429267413814265248164610048,{47,9343,15607,16381,1048573,1674271,2195383})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node145
    · exact node147

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node148 : Forest 28 1756483 0 40564819207303340847894502572032 {15607,16381,52321,274423,1048573,1756483} := by
  apply verified (z := 1756484) (H := 24409347) (e := 31) divs
    (fun p => if p = 15607 then (1/12204673) else if p = 16381 then (1/12204673) else if p = 52321 then (1/3348543) else if p = 274423 then (1/1097691) else if p = 1048573 then (1/12204673) else if p = 1756483 then (1/12204673) else 0) (1/12204673) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node162 : Forest 28 524287 0 664613997892457936451903530140172288 {9343,16381,52321,131071,403063,499423,524287} := by
  apply verified (z := 1048574) (H := 11259136) (e := 31) divs
    (fun p => if p = 9343 then (2/11259135) else if p = 16381 then (2/11259135) else if p = 52321 then (1/837135) else if p = 131071 then (1/2097135) else if p = 403063 then (2/11259135) else if p = 499423 then (2/11259135) else if p = 524287 then (2/11259135) else 0) (2/11259135) [(1048573,0,1329227995784915872903807060280344576,{9343,16381,52321,131071,403063,499423,1048573})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node163

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node30 : Forest 29 2178271 0 1298074214633706907132624082305024 {13183,16381,499423,524287,1756483,2178271} := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node31 : Forest 29 8713087 0 5192296858534827628530496329220096 {13183,16381,499423,524287,1756483,8713087} := by
  apply verified (z := 33548288) (H := 617800442) (e := 31) divs
    (fun p => if p = 13183 then (2/617800441) else if p = 16381 then (2/617800441) else if p = 499423 then (1/31963071) else if p = 524287 then (2/617800441) else if p = 1756483 then (2/617800441) else if p = 8713087 then (2/617800441) else 0) (2/617800441) [(16777183,0,166153499473114484112975882535043072,{13183,16381,499423,1756483,8713087,16777183}),(33548287,0,10633823966279326983230456482242756608,{13183,499423,524287,1756483,8713087,33548287})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node32
    · exact node35

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node37 : Forest 29 16777183 0 1298074214633706907132624082305024 {13183,16381,68071,499423,1756483,16777183} := by
  apply verified (z := 16777184) (H := 2668647246) (e := 31) divs
    (fun p => if p = 13183 then (2/2668647245) else if p = 16381 then (1/16774143) else if p = 68071 then (1/69704703) else if p = 499423 then (1/31963071) else if p = 1756483 then (2/2668647245) else if p = 16777183 then (2/2668647245) else 0) (2/2668647245) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node39 : Forest 29 2478403 0 1298074214633706907132624082305024 {9343,16381,499423,524287,2178271,2478403} := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node40 : Forest 29 3079627 0 1298074214633706907132624082305024 {9343,13183,499423,524287,2178271,3079627} := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node42 : Forest 29 8713087 0 5192296858534827628530496329220096 {9343,16381,499423,524287,2478403,8713087} := by
  apply verified (z := 16777184) (H := 173475903) (e := 31) divs
    (fun p => if p = 9343 then (1/86737951) else if p = 16381 then (1/16774143) else if p = 499423 then (1/31963071) else if p = 524287 then (1/86737951) else if p = 2478403 then (1/86737951) else if p = 8713087 then (1/86737951) else 0) (1/86737951) [(16777183,0,166153499473114484112975882535043072,{9343,16381,499423,2478403,8713087,16777183})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node43

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node45 : Forest 29 8713087 0 5192296858534827628530496329220096 {9343,13183,499423,524287,3079627,8713087} := by
  apply verified (z := 8713088) (H := 129303166) (e := 31) divs
    (fun p => if p = 9343 then (2/129303165) else if p = 13183 then (2/129303165) else if p = 499423 then (1/31963071) else if p = 524287 then (1/8388591) else if p = 3079627 then (2/129303165) else if p = 8713087 then (2/129303165) else 0) (2/129303165) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node50 : Forest 29 2178271 0 332306998946228968225951765070086144 {9343,13183,15607,16381,770047,1048573,2178271} := by
  apply verified (z := 33548288) (H := 1131610920) (e := 31) divs
    (fun p => if p = 9343 then (1/153075711) else if p = 13183 then (2/1131610919) else if p = 15607 then (2/1131610919) else if p = 16381 then (2/1131610919) else if p = 770047 then (2/1131610919) else if p = 1048573 then (2/1131610919) else if p = 2178271 then (2/1131610919) else 0) (2/1131610919) [(33548287,0,680564733841876926926749214863536422912,{9343,13183,15607,770047,1048573,2178271,33548287})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node51

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node60 : Forest 29 770047 0 87112285931760246646623899502532662132736 {9343,13183,16381,131071,272287,499423,524287,770047} := by
  apply verified (z := 770048) (H := 140912885) (e := 31) divs
    (fun p => if p = 9343 then (1/70456442) else if p = 13183 then (1/70456442) else if p = 16381 then (1/16774143) else if p = 131071 then (1/2097135) else if p = 272287 then (1/70456442) else if p = 499423 then (1/31963071) else if p = 524287 then (1/524286) else if p = 770047 then (1/70456442) else 0) (1/70456442) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node79 : Forest 29 1756483 0 20282409603651670423947251286016 {15607,16381,34303,131071,1674271,1756483} := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node80 : Forest 29 3079627 0 20282409603651670423947251286016 {9343,15607,34303,131071,1674271,3079627} := by
  apply verified (z := 4194272) (H := 247441866) (e := 31) divs
    (fun p => if p = 9343 then (2/247441865) else if p = 15607 then (2/247441865) else if p = 34303 then (2/247441865) else if p = 131071 then (1/33554175) else if p = 1674271 then (2/247441865) else if p = 3079627 then (2/247441865) else 0) (2/247441865) [(4194271,0,649037107316853453566312041152512,{9343,15607,34303,1674271,3079627,4194271})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node81

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node82 : Forest 29 4194271 0 162259276829213363391578010288128 {47,9343,15607,16381,34303,1674271,4194271} := by
  apply verified (z := 4194272) (H := 181489460) (e := 31) divs
    (fun p => if p = 47 then (2/181489459) else if p = 9343 then (2/181489459) else if p = 15607 then (2/181489459) else if p = 16381 then (1/16774143) else if p = 34303 then (2/181489459) else if p = 1674271 then (2/181489459) else if p = 4194271 then (1/16777083) else 0) (2/181489459) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node84 : Forest 29 4194271 0 20282409603651670423947251286016 {15607,16381,34303,52321,1756483,4194271} := by
  apply verified (z := 6697088) (H := 144978149) (e := 31) divs
    (fun p => if p = 15607 then (1/72489074) else if p = 16381 then (1/16774143) else if p = 34303 then (1/72489074) else if p = 52321 then (1/13394175) else if p = 1756483 then (1/72489074) else if p = 4194271 then (1/16777083) else 0) (1/72489074) [(6697087,0,2596148429267413814265248164610048,{15607,16381,34303,1756483,4194271,6697087})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node85

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node88 : Forest 29 4194271 0 20282409603651670423947251286016 {9343,15607,34303,52321,3079627,4194271} := by
  apply verified (z := 4194272) (H := 76847962) (e := 31) divs
    (fun p => if p = 9343 then (2/76847961) else if p = 15607 then (2/76847961) else if p = 34303 then (2/76847961) else if p = 52321 then (1/3348543) else if p = 3079627 then (2/76847961) else if p = 4194271 then (1/16777083) else 0) (2/76847961) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node91 : Forest 29 524287 0 162259276829213363391578010288128 {47,9343,16381,52321,274423,499423,524287} := by
  apply verified (z := 3079628) (H := 38813029) (e := 31) divs
    (fun p => if p = 47 then (1/19406514) else if p = 9343 then (1/19406514) else if p = 16381 then (1/16774143) else if p = 52321 then (1/3348543) else if p = 274423 then (1/19406514) else if p = 499423 then (1/19406514) else if p = 524287 then (1/8388591) else 0) (1/19406514) [(770047,0,2658455991569831745807614120560689152,{9343,16381,52321,274423,499423,524287,770047}),(1048573,0,324518553658426726783156020576256,{47,9343,16381,52321,274423,499423,1048573}),(1674271,0,5192296858534827628530496329220096,{47,9343,16381,274423,499423,524287,1674271}),(1756483,0,649037107316853453566312041152512,{16381,52321,274423,499423,524287,1756483}),(2195383,0,1298074214633706907132624082305024,{47,9343,16381,52321,499423,524287,2195383}),(3079627,0,649037107316853453566312041152512,{9343,52321,274423,499423,524287,3079627})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact node92
    · exact node93
    · exact node105
    · exact node117
    · exact node129
    · exact node132

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node133 : Forest 29 770047 0 5070602400912917605986812821504 {9343,16381,52321,274423,499423,770047} := by
  apply verified (z := 1674272) (H := 22622735) (e := 31) divs
    (fun p => if p = 9343 then (1/11311367) else if p = 16381 then (1/11311367) else if p = 52321 then (1/3348543) else if p = 274423 then (1/1097691) else if p = 499423 then (1/11311367) else if p = 770047 then (1/11311367) else 0) (1/11311367) [(1674271,0,162259276829213363391578010288128,{9343,16381,274423,499423,770047,1674271})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node134

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node135 : Forest 29 1674271 0 9903520314283042199192993792 {47,9343,16381,274423,499423,1674271} := by
  apply verified (z := 1674272) (H := 48593268) (e := 31) divs
    (fun p => if p = 47 then (46836785/42676599403347) else if p = 9343 then (2/48593267) else if p = 16381 then (1/16774143) else if p = 274423 then (1/1097691) else if p = 499423 then (2/48593267) else if p = 1674271 then (2/48593267) else 0) (2/48593267) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node137 : Forest 29 770047 0 83076749736557242056487941267521536 {9343,15607,16381,52321,274423,524287,770047} := by
  apply verified (z := 1674272) (H := 24153411) (e := 31) divs
    (fun p => if p = 9343 then (1/12076705) else if p = 15607 then (1/12076705) else if p = 16381 then (1/12076705) else if p = 52321 then (1/3348543) else if p = 274423 then (1/1097691) else if p = 524287 then (1/8388591) else if p = 770047 then (1/12076705) else 0) (1/12076705) [(1048573,0,166153499473114484112975882535043072,{9343,15607,16381,52321,274423,770047,1048573}),(1674271,0,2658455991569831745807614120560689152,{9343,15607,16381,274423,524287,770047,1674271})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node138
    · exact node142

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node143 : Forest 29 1048573 0 10141204801825835211973625643008 {47,9343,15607,16381,52321,274423,1048573} := by
  apply verified (z := 1756484) (H := 61140341) (e := 31) divs
    (fun p => if p = 47 then (5078110/8609681151753) else if p = 9343 then (1/30570170) else if p = 15607 then (1/30570170) else if p = 16381 then (1/16774143) else if p = 52321 then (1/3348543) else if p = 274423 then (1/1097691) else if p = 1048573 then (1/30570170) else 0) (1/30570170) [(1674271,0,324518553658426726783156020576256,{47,9343,15607,16381,274423,1048573,1674271}),(1756483,0,40564819207303340847894502572032,{15607,16381,52321,274423,1048573,1756483})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node144
    · exact node148

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node149 : Forest 29 1674271 0 162259276829213363391578010288128 {47,9343,15607,16381,274423,524287,1674271} := by
  apply verified (z := 1674272) (H := 52643158) (e := 31) divs
    (fun p => if p = 47 then (807725/733863156299) else if p = 9343 then (2/52643157) else if p = 15607 then (2/52643157) else if p = 16381 then (1/16774143) else if p = 274423 then (1/1097691) else if p = 524287 then (1/8388591) else if p = 1674271 then (2/52643157) else 0) (2/52643157) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node153 : Forest 29 770047 0 332306998946228968225951765070086144 {9343,16381,34303,52321,499423,524287,770047} := by
  apply verified (z := 770048) (H := 102716843) (e := 31) divs
    (fun p => if p = 9343 then (1/51358421) else if p = 16381 then (1/16774143) else if p = 34303 then (1/51358421) else if p = 52321 then (1/837135) else if p = 499423 then (1/31963071) else if p = 524287 then (1/524286) else if p = 770047 then (1/51358421) else 0) (1/51358421) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node161 : Forest 29 499423 0 1267650600228229401496703205376 {9343,16381,52321,131071,403063,499423} := by
  apply verified (z := 524288) (H := 6774959) (e := 31) divs
    (fun p => if p = 9343 then (1/3387479) else if p = 16381 then (1/3387479) else if p = 52321 then (1/837135) else if p = 131071 then (1/2097135) else if p = 403063 then (1/3387479) else if p = 499423 then (1/3387479) else 0) (1/3387479) [(524287,0,664613997892457936451903530140172288,{9343,16381,52321,131071,403063,499423,524287})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node162

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node27 : Forest 30 770047 0 166153499473114484112975882535043072 {9343,13183,16381,68071,499423,524287,770047} := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node28 : Forest 30 1048573 0 20282409603651670423947251286016 {47,9343,13183,16381,68071,499423,1048573} := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node29 : Forest 30 1756483 0 40564819207303340847894502572032 {13183,16381,68071,499423,524287,1756483} := by
  apply verified (z := 16777184) (H := 222821748) (e := 31) divs
    (fun p => if p = 13183 then (2/222821747) else if p = 16381 then (1/16774143) else if p = 68071 then (1/69704703) else if p = 499423 then (1/31963071) else if p = 524287 then (2/222821747) else if p = 1756483 then (2/222821747) else 0) (2/222821747) [(2178271,0,1298074214633706907132624082305024,{13183,16381,499423,524287,1756483,2178271}),(8713087,0,5192296858534827628530496329220096,{13183,16381,499423,524287,1756483,8713087}),(16777183,0,1298074214633706907132624082305024,{13183,16381,68071,499423,1756483,16777183})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact node30
    · exact node31
    · exact node37

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node38 : Forest 30 2178271 0 324518553658426726783156020576256 {47,9343,13183,16381,499423,524287,2178271} := by
  apply verified (z := 3079628) (H := 465910222) (e := 31) divs
    (fun p => if p = 47 then (2/465910221) else if p = 9343 then (1/153075711) else if p = 13183 then (2/465910221) else if p = 16381 then (1/16774143) else if p = 499423 then (1/31963071) else if p = 524287 then (1/8388591) else if p = 2178271 then (2/465910221) else 0) (2/465910221) [(2478403,0,1298074214633706907132624082305024,{9343,16381,499423,524287,2178271,2478403}),(3079627,0,1298074214633706907132624082305024,{9343,13183,499423,524287,2178271,3079627})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node39
    · exact node40

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node41 : Forest 30 2478403 0 40564819207303340847894502572032 {9343,16381,68071,499423,524287,2478403} := by
  apply verified (z := 8713088) (H := 115824720) (e := 31) divs
    (fun p => if p = 9343 then (2/115824719) else if p = 16381 then (1/16774143) else if p = 68071 then (2/115824719) else if p = 499423 then (1/31963071) else if p = 524287 then (1/8388591) else if p = 2478403 then (2/115824719) else 0) (2/115824719) [(8713087,0,5192296858534827628530496329220096,{9343,16381,499423,524287,2478403,8713087})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node42

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node44 : Forest 30 3079627 0 40564819207303340847894502572032 {9343,13183,68071,499423,524287,3079627} := by
  apply verified (z := 8713088) (H := 94312854) (e := 31) divs
    (fun p => if p = 9343 then (2/94312853) else if p = 13183 then (2/94312853) else if p = 68071 then (2/94312853) else if p = 499423 then (1/31963071) else if p = 524287 then (1/8388591) else if p = 3079627 then (2/94312853) else 0) (2/94312853) [(8713087,0,5192296858534827628530496329220096,{9343,13183,499423,524287,3079627,8713087})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node45

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node49 : Forest 30 1048573 0 10384593717069655257060992658440192 {9343,13183,15607,16381,68071,770047,1048573} := by
  apply verified (z := 2178272) (H := 90208239) (e := 31) divs
    (fun p => if p = 9343 then (1/45104119) else if p = 13183 then (1/45104119) else if p = 15607 then (1/45104119) else if p = 16381 then (1/16774143) else if p = 68071 then (1/4356543) else if p = 770047 then (1/45104119) else if p = 1048573 then (1/45104119) else 0) (1/45104119) [(2178271,0,332306998946228968225951765070086144,{9343,13183,15607,16381,770047,1048573,2178271})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node50

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node54 : Forest 30 1756483 0 2535301200456458802993406410752 {13183,15607,16381,68071,1048573,1756483} := by
  apply verified (z := 1756484) (H := 97708172) (e := 31) divs
    (fun p => if p = 13183 then (2/97708171) else if p = 15607 then (2/97708171) else if p = 16381 then (1/16774143) else if p = 68071 then (1/1089135) else if p = 1048573 then (2/97708171) else if p = 1756483 then (2/97708171) else 0) (2/97708171) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node55 : Forest 30 2178271 0 20282409603651670423947251286016 {47,9343,13183,15607,16381,1048573,2178271} := by
  apply verified (z := 2178272) (H := 33622572) (e := 31) divs
    (fun p => if p = 47 then (31144169/41665123605771) else if p = 9343 then (2/33622571) else if p = 13183 then (2/33622571) else if p = 15607 then (2/33622571) else if p = 16381 then (1/16774143) else if p = 1048573 then (2/33622571) else if p = 2178271 then (2/33622571) else 0) (2/33622571) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node59 : Forest 30 524287 0 5316911983139663491615228241121378304 {47,9343,13183,16381,131071,272287,499423,524287} := by
  apply verified (z := 770048) (H := 36255968) (e := 31) divs
    (fun p => if p = 47 then (34499485/31841476714047) else if p = 9343 then (2/36255967) else if p = 13183 then (2/36255967) else if p = 16381 then (1/16774143) else if p = 131071 then (1/2097135) else if p = 272287 then (2/36255967) else if p = 499423 then (2/36255967) else if p = 524287 then (1/524286) else 0) (2/36255967) [(770047,0,87112285931760246646623899502532662132736,{9343,13183,16381,131071,272287,499423,524287,770047})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node60

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node74 : Forest 30 274423 0 1267650600228229401496703205376 {47,9343,15607,16381,52321,131071,274423} := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node75 : Forest 30 499423 0 5070602400912917605986812821504 {47,9343,16381,34303,52321,131071,499423} := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node76 : Forest 30 524287 0 83076749736557242056487941267521536 {47,9343,15607,16381,34303,52321,131071,524287} := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node77 : Forest 30 770047 0 2596148429267413814265248164610048 {9343,15607,16381,34303,52321,131071,770047} := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node78 : Forest 30 1674271 0 5070602400912917605986812821504 {47,9343,15607,16381,34303,131071,1674271} := by
  apply verified (z := 4194272) (H := 92522416) (e := 31) divs
    (fun p => if p = 47 then (2/92522415) else if p = 9343 then (2/92522415) else if p = 15607 then (2/92522415) else if p = 16381 then (1/16774143) else if p = 34303 then (2/92522415) else if p = 131071 then (1/33554175) else if p = 1674271 then (2/92522415) else 0) (2/92522415) [(1756483,0,20282409603651670423947251286016,{15607,16381,34303,131071,1674271,1756483}),(3079627,0,20282409603651670423947251286016,{9343,15607,34303,131071,1674271,3079627}),(4194271,0,162259276829213363391578010288128,{47,9343,15607,16381,34303,1674271,4194271})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact node79
    · exact node80
    · exact node82

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node83 : Forest 30 1756483 0 633825300114114700748351602688 {15607,16381,34303,52321,131071,1756483} := by
  apply verified (z := 4194272) (H := 77771992) (e := 31) divs
    (fun p => if p = 15607 then (2/77771991) else if p = 16381 then (1/16774143) else if p = 34303 then (2/77771991) else if p = 52321 then (1/3348543) else if p = 131071 then (1/33554175) else if p = 1756483 then (2/77771991) else 0) (2/77771991) [(4194271,0,20282409603651670423947251286016,{15607,16381,34303,52321,1756483,4194271})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node84

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node87 : Forest 30 3079627 0 633825300114114700748351602688 {9343,15607,34303,52321,131071,3079627} := by
  apply verified (z := 4194272) (H := 52705884) (e := 31) divs
    (fun p => if p = 9343 then (2/52705883) else if p = 15607 then (2/52705883) else if p = 34303 then (2/52705883) else if p = 52321 then (1/3348543) else if p = 131071 then (2/52705883) else if p = 3079627 then (2/52705883) else 0) (2/52705883) [(4194271,0,20282409603651670423947251286016,{9343,15607,34303,52321,3079627,4194271})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node88

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node90 : Forest 30 499423 0 309485009821345068724781056 {47,9343,16381,52321,274423,499423} := by
  apply verified (z := 1674272) (H := 13043120) (e := 31) divs
    (fun p => if p = 47 then (11286637/11455001873679) else if p = 9343 then (2/13043119) else if p = 16381 then (2/13043119) else if p = 52321 then (1/3348543) else if p = 274423 then (1/1097691) else if p = 499423 then (2/13043119) else 0) (2/13043119) [(524287,0,162259276829213363391578010288128,{47,9343,16381,52321,274423,499423,524287}),(770047,0,5070602400912917605986812821504,{9343,16381,52321,274423,499423,770047}),(1674271,0,9903520314283042199192993792,{47,9343,16381,274423,499423,1674271})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact node91
    · exact node133
    · exact node135

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node136 : Forest 30 524287 0 5070602400912917605986812821504 {47,9343,15607,16381,52321,274423,524287} := by
  apply verified (z := 1674272) (H := 14232810) (e := 31) divs
    (fun p => if p = 47 then (12476327/12499836408969) else if p = 9343 then (2/14232809) else if p = 15607 then (2/14232809) else if p = 16381 then (2/14232809) else if p = 52321 then (1/3348543) else if p = 274423 then (1/1097691) else if p = 524287 then (2/14232809) else 0) (2/14232809) [(770047,0,83076749736557242056487941267521536,{9343,15607,16381,52321,274423,524287,770047}),(1048573,0,10141204801825835211973625643008,{47,9343,15607,16381,52321,274423,1048573}),(1674271,0,162259276829213363391578010288128,{47,9343,15607,16381,274423,524287,1674271})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact node137
    · exact node143
    · exact node149

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node150 : Forest 30 770047 0 158456325028528675187087900672 {9343,15607,16381,52321,274423,770047} := by
  apply verified (z := 770048) (H := 10608853) (e := 31) divs
    (fun p => if p = 9343 then (1/5304426) else if p = 15607 then (1/5304426) else if p = 16381 then (1/5304426) else if p = 52321 then (1/837135) else if p = 274423 then (1/1097691) else if p = 770047 then (1/5304426) else 0) (1/5304426) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node152 : Forest 30 524287 0 20282409603651670423947251286016 {47,9343,16381,34303,52321,499423,524287} := by
  apply verified (z := 770048) (H := 28105114) (e := 31) divs
    (fun p => if p = 47 then (8782877/8227687515411) else if p = 9343 then (2/28105113) else if p = 16381 then (2/28105113) else if p = 34303 then (2/28105113) else if p = 52321 then (1/837135) else if p = 499423 then (2/28105113) else if p = 524287 then (1/524286) else 0) (2/28105113) [(770047,0,332306998946228968225951765070086144,{9343,16381,34303,52321,499423,524287,770047})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node153

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node160 : Forest 30 403063 0 39614081257132168796771975168 {9343,15607,16381,52321,131071,403063} := by
  apply verified (z := 499424) (H := 15177597) (e := 19) divs
    (fun p => if p = 9343 then (1/7588798) else if p = 15607 then (1/7588798) else if p = 16381 then (1/7588798) else if p = 52321 then (1/837135) else if p = 131071 then (1/2097135) else if p = 403063 then (1/7588798) else 0) (1/7588798) [(499423,0,1267650600228229401496703205376,{9343,16381,52321,131071,403063,499423})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node161

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node164 : Forest 30 499423 0 158456325028528675187087900672 {9343,16381,50383,52321,131071,499423} := by
  apply verified (z := 499424) (H := 14311140) (e := 19) divs
    (fun p => if p = 9343 then (2/14311139) else if p = 16381 then (2/14311139) else if p = 50383 then (2/14311139) else if p = 52321 then (1/837135) else if p = 131071 then (1/2097135) else if p = 499423 then (2/14311139) else 0) (2/14311139) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node26 : Forest 31 524287 0 10141204801825835211973625643008 {47,9343,13183,16381,68071,499423,524287} := by
  apply verified (z := 3079628) (H := 60093365) (e := 31) divs
    (fun p => if p = 47 then (1/30046682) else if p = 9343 then (1/30046682) else if p = 13183 then (1/30046682) else if p = 16381 then (1/16774143) else if p = 68071 then (1/4356543) else if p = 499423 then (1/30046682) else if p = 524287 then (1/8388591) else 0) (1/30046682) [(770047,0,166153499473114484112975882535043072,{9343,13183,16381,68071,499423,524287,770047}),(1048573,0,20282409603651670423947251286016,{47,9343,13183,16381,68071,499423,1048573}),(1756483,0,40564819207303340847894502572032,{13183,16381,68071,499423,524287,1756483}),(2178271,0,324518553658426726783156020576256,{47,9343,13183,16381,499423,524287,2178271}),(2478403,0,40564819207303340847894502572032,{9343,16381,68071,499423,524287,2478403}),(3079627,0,40564819207303340847894502572032,{9343,13183,68071,499423,524287,3079627})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact node27
    · exact node28
    · exact node29
    · exact node38
    · exact node41
    · exact node44

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node46 : Forest 31 770047 0 316912650057057350374175801344 {9343,13183,16381,68071,499423,770047} := by
  apply verified (z := 770048) (H := 88393664) (e := 31) divs
    (fun p => if p = 9343 then (2/88393663) else if p = 13183 then (2/88393663) else if p = 16381 then (1/16774143) else if p = 68071 then (1/1089135) else if p = 499423 then (1/31963071) else if p = 770047 then (2/88393663) else 0) (2/88393663) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node48 : Forest 31 770047 0 5192296858534827628530496329220096 {9343,13183,15607,16381,68071,524287,770047} := by
  apply verified (z := 1048574) (H := 92941829) (e := 31) divs
    (fun p => if p = 9343 then (1/46470914) else if p = 13183 then (1/46470914) else if p = 15607 then (1/46470914) else if p = 16381 then (1/16774143) else if p = 68071 then (1/1089135) else if p = 524287 then (1/8388591) else if p = 770047 then (1/46470914) else 0) (1/46470914) [(1048573,0,10384593717069655257060992658440192,{9343,13183,15607,16381,68071,770047,1048573})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node49

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node53 : Forest 31 1048573 0 633825300114114700748351602688 {47,9343,13183,15607,16381,68071,1048573} := by
  apply verified (z := 2178272) (H := 25035252) (e := 31) divs
    (fun p => if p = 47 then (22556849/31023708074451) else if p = 9343 then (2/25035251) else if p = 13183 then (2/25035251) else if p = 15607 then (2/25035251) else if p = 16381 then (2/25035251) else if p = 68071 then (1/4356543) else if p = 1048573 then (2/25035251) else 0) (2/25035251) [(1756483,0,2535301200456458802993406410752,{13183,15607,16381,68071,1048573,1756483}),(2178271,0,20282409603651670423947251286016,{47,9343,13183,15607,16381,1048573,2178271})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node54
    · exact node55

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node58 : Forest 31 499423 0 10141204801825835211973625643008 {47,9343,13183,16381,131071,272287,499423} := by
  apply verified (z := 524288) (H := 7444673) (e := 31) divs
    (fun p => if p = 47 then (1/385023) else if p = 9343 then (1/3722336) else if p = 13183 then (1/3722336) else if p = 16381 then (1/3722336) else if p = 131071 then (1/2097135) else if p = 272287 then (1/3722336) else if p = 499423 then (1/3722336) else 0) (1/3722336) [(524287,0,5316911983139663491615228241121378304,{47,9343,13183,16381,131071,272287,499423,524287})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node59

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node61 : Forest 31 524287 0 166153499473114484112975882535043072 {47,9343,13183,15607,16381,131071,272287,524287} := by
  apply verified (z := 524288) (H := 24431765) (e := 31) divs
    (fun p => if p = 47 then (1/385023) else if p = 9343 then (1/12215882) else if p = 13183 then (1/12215882) else if p = 15607 then (1/12215882) else if p = 16381 then (1/12215882) else if p = 131071 then (1/2097135) else if p = 272287 then (1/12215882) else if p = 524287 then (1/524286) else 0) (1/12215882) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node63 : Forest 31 524287 0 166153499473114484112975882535043072 {47,67,127,9343,13183,16381,131071,499423,524287} := by
  apply verified (z := 524288) (H := 21127257) (e := 31) divs
    (fun p => if p = 47 then (1/385023) else if p = 67 then (621103/413288740965) else if p = 127 then (2222347/4421512135680) else if p = 9343 then (1/10563628) else if p = 13183 then (1/10563628) else if p = 16381 then (1/10563628) else if p = 131071 then (1/2097135) else if p = 499423 then (1/10563628) else if p = 524287 then (1/524286) else 0) (1/10563628) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node73 : Forest 31 131071 0 158456325028528675187087900672 {47,9343,15607,16381,34303,52321,131071} := by
  apply verified (z := 3079628) (H := 41526598) (e := 31) divs
    (fun p => if p = 47 then (2/41526597) else if p = 9343 then (2/41526597) else if p = 15607 then (2/41526597) else if p = 16381 then (1/16774143) else if p = 34303 then (2/41526597) else if p = 52321 then (1/3348543) else if p = 131071 then (1/2097135) else 0) (2/41526597) [(274423,0,1267650600228229401496703205376,{47,9343,15607,16381,52321,131071,274423}),(499423,0,5070602400912917605986812821504,{47,9343,16381,34303,52321,131071,499423}),(524287,0,83076749736557242056487941267521536,{47,9343,15607,16381,34303,52321,131071,524287}),(770047,0,2596148429267413814265248164610048,{9343,15607,16381,34303,52321,131071,770047}),(1674271,0,5070602400912917605986812821504,{47,9343,15607,16381,34303,131071,1674271}),(1756483,0,633825300114114700748351602688,{15607,16381,34303,52321,131071,1756483}),(3079627,0,633825300114114700748351602688,{9343,15607,34303,52321,131071,3079627})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact node74
    · exact node75
    · exact node76
    · exact node77
    · exact node78
    · exact node83
    · exact node87

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node89 : Forest 31 274423 0 9671406556917033397649408 {47,9343,15607,16381,52321,274423} := by
  apply verified (z := 770048) (H := 7891023) (e := 31) divs
    (fun p => if p = 47 then (3067270/3465109526151) else if p = 9343 then (1/3945511) else if p = 15607 then (1/3945511) else if p = 16381 then (1/3945511) else if p = 52321 then (1/837135) else if p = 274423 then (1/1097691) else 0) (1/3945511) [(499423,0,309485009821345068724781056,{47,9343,16381,52321,274423,499423}),(524287,0,5070602400912917605986812821504,{47,9343,15607,16381,52321,274423,524287}),(770047,0,158456325028528675187087900672,{9343,15607,16381,52321,274423,770047})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact node90
    · exact node136
    · exact node150

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node151 : Forest 31 499423 0 38685626227668133590597632 {47,9343,16381,34303,52321,499423} := by
  apply verified (z := 524288) (H := 5960599) (e := 31) divs
    (fun p => if p = 47 then (1/385023) else if p = 9343 then (1/2980299) else if p = 16381 then (1/2980299) else if p = 34303 then (1/2980299) else if p = 52321 then (1/837135) else if p = 499423 then (1/2980299) else 0) (1/2980299) [(524287,0,20282409603651670423947251286016,{47,9343,16381,34303,52321,499423,524287})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node152

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node154 : Forest 31 524287 0 633825300114114700748351602688 {47,9343,15607,16381,34303,52321,524287} := by
  apply verified (z := 524288) (H := 19836333) (e := 31) divs
    (fun p => if p = 47 then (1/385023) else if p = 9343 then (1/9918166) else if p = 15607 then (1/9918166) else if p = 16381 then (1/9918166) else if p = 34303 then (1/9918166) else if p = 52321 then (1/837135) else if p = 524287 then (1/524286) else 0) (1/9918166) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node156 : Forest 31 274423 0 633825300114114700748351602688 {47,9343,15607,16381,26161,131071,274423} := by
  apply verified (z := 274424) (H := 2718688) (e := 19) divs
    (fun p => if p = 47 then (1/385023) else if p = 9343 then (2/2718687) else if p = 15607 then (1/249711) else if p = 16381 then (2/2718687) else if p = 26161 then (2/2718687) else if p = 131071 then (2/2718687) else if p = 274423 then (1/1097691) else 0) (2/2718687) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node159 : Forest 31 131071 0 4951760157141521099596496896 {9343,15607,16381,50383,52321,131071} := by
  apply verified (z := 499424) (H := 3850832) (e := 19) divs
    (fun p => if p = 9343 then (2/3850831) else if p = 15607 then (2/3850831) else if p = 16381 then (2/3850831) else if p = 50383 then (2/3850831) else if p = 52321 then (1/837135) else if p = 131071 then (2/3850831) else 0) (2/3850831) [(403063,0,39614081257132168796771975168,{9343,15607,16381,52321,131071,403063}),(499423,0,158456325028528675187087900672,{9343,16381,50383,52321,131071,499423})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node160
    · exact node164

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node189 : Forest 31 274423 0 1267650600228229401496703205376 {127,13183,13723,15607,16381,131071,274423} := by
  apply verified (z := 274424) (H := 10319176) (e := 19) divs
    (fun p => if p = 127 then (464713/1151785036800) else if p = 13183 then (2/10319175) else if p = 13723 then (2/10319175) else if p = 15607 then (1/249711) else if p = 16381 then (2/10319175) else if p = 131071 then (1/2097135) else if p = 274423 then (1/1097691) else 0) (2/10319175) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node24 : Forest 32 131071 0 79228162514264337593543950336 {47,9343,13183,15607,16381,68071,131071} := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node25 : Forest 32 499423 0 19342813113834066795298816 {47,9343,13183,16381,68071,499423} := by
  apply verified (z := 770048) (H := 45177628) (e := 31) divs
    (fun p => if p = 47 then (14473715/13225614771369) else if p = 9343 then (2/45177627) else if p = 13183 then (2/45177627) else if p = 16381 then (1/16774143) else if p = 68071 then (1/1089135) else if p = 499423 then (2/45177627) else 0) (2/45177627) [(524287,0,10141204801825835211973625643008,{47,9343,13183,16381,68071,499423,524287}),(770047,0,316912650057057350374175801344,{9343,13183,16381,68071,499423,770047})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node26
    · exact node46

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node47 : Forest 32 524287 0 316912650057057350374175801344 {47,9343,13183,15607,16381,68071,524287} := by
  apply verified (z := 1048574) (H := 16356857) (e := 31) divs
    (fun p => if p = 47 then (7300187/7182630785148) else if p = 9343 then (1/8178428) else if p = 13183 then (1/8178428) else if p = 15607 then (1/8178428) else if p = 16381 then (1/8178428) else if p = 68071 then (1/1089135) else if p = 524287 then (1/8178428) else 0) (1/8178428) [(770047,0,5192296858534827628530496329220096,{9343,13183,15607,16381,68071,524287,770047}),(1048573,0,633825300114114700748351602688,{47,9343,13183,15607,16381,68071,1048573})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node48
    · exact node53

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node57 : Forest 32 272287 0 316912650057057350374175801344 {47,9343,13183,15607,16381,131071,272287} := by
  apply verified (z := 524288) (H := 5592226) (e := 31) divs
    (fun p => if p = 47 then (1/385023) else if p = 9343 then (2/5592225) else if p = 13183 then (2/5592225) else if p = 15607 then (2/5592225) else if p = 16381 then (2/5592225) else if p = 131071 then (1/2097135) else if p = 272287 then (2/5592225) else 0) (2/5592225) [(499423,0,10141204801825835211973625643008,{47,9343,13183,16381,131071,272287,499423}),(524287,0,166153499473114484112975882535043072,{47,9343,13183,15607,16381,131071,272287,524287})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node58
    · exact node61

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node62 : Forest 32 499423 0 316912650057057350374175801344 {47,67,127,9343,13183,16381,131071,499423} := by
  apply verified (z := 524288) (H := 5145542) (e := 31) divs
    (fun p => if p = 47 then (1/385023) else if p = 67 then (3893581/3221005755180) else if p = 127 then (2/5145541) else if p = 9343 then (2/5145541) else if p = 13183 then (2/5145541) else if p = 16381 then (2/5145541) else if p = 131071 then (1/2097135) else if p = 499423 then (2/5145541) else 0) (2/5145541) [(524287,0,166153499473114484112975882535043072,{47,67,127,9343,13183,16381,131071,499423,524287})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node63

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node72 : Forest 32 52321 0 1208925819614629174706176 {47,9343,15607,16381,34303,52321} := by
  apply verified (z := 524288) (H := 4590826) (e := 31) divs
    (fun p => if p = 47 then (1/385023) else if p = 9343 then (2/4590825) else if p = 15607 then (2/4590825) else if p = 16381 then (2/4590825) else if p = 34303 then (2/4590825) else if p = 52321 then (1/837135) else 0) (2/4590825) [(131071,0,158456325028528675187087900672,{47,9343,15607,16381,34303,52321,131071}),(274423,0,9671406556917033397649408,{47,9343,15607,16381,52321,274423}),(499423,0,38685626227668133590597632,{47,9343,16381,34303,52321,499423}),(524287,0,633825300114114700748351602688,{47,9343,15607,16381,34303,52321,524287})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact node73
    · exact node89
    · exact node151
    · exact node154

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node155 : Forest 32 131071 0 79228162514264337593543950336 {47,9343,15607,16381,26161,34303,131071} := by
  apply verified (z := 274424) (H := 2228160) (e := 19) divs
    (fun p => if p = 47 then (1/385023) else if p = 9343 then (2/2228159) else if p = 15607 then (1/249711) else if p = 16381 then (2/2228159) else if p = 26161 then (2/2228159) else if p = 34303 then (2/2228159) else if p = 131071 then (2/2228159) else 0) (2/2228159) [(274423,0,633825300114114700748351602688,{47,9343,15607,16381,26161,131071,274423})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node156

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node158 : Forest 32 52321 0 37778931862957161709568 {9343,15607,16381,50383,52321} := by
  apply verified (z := 131072) (H := 1942645) (e := 19) divs
    (fun p => if p = 9343 then (1/971322) else if p = 15607 then (1/249711) else if p = 16381 then (1/971322) else if p = 50383 then (1/201531) else if p = 52321 then (1/837135) else 0) (1/971322) [(131071,0,4951760157141521099596496896,{9343,15607,16381,50383,52321,131071})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node159

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node188 : Forest 32 131071 0 158456325028528675187087900672 {127,13183,13723,15607,16381,34303,131071} := by
  apply verified (z := 274424) (H := 2690360) (e := 19) divs
    (fun p => if p = 127 then (2/2690359) else if p = 13183 then (2/2690359) else if p = 13723 then (2/2690359) else if p = 15607 then (1/249711) else if p = 16381 then (2/2690359) else if p = 34303 then (2/2690359) else if p = 131071 then (2/2690359) else 0) (2/2690359) [(274423,0,1267650600228229401496703205376,{127,13183,13723,15607,16381,131071,274423})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node189

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node204 : Forest 32 52321 0 37778931862957161709568 {13723,15607,16381,34303,52321} := by
  apply verified (z := 52322) (H := 816409) (e := 17) divs
    (fun p => if p = 13723 then (1/408204) else if p = 15607 then (1/249711) else if p = 16381 then (1/408204) else if p = 34303 then (1/137211) else if p = 52321 then (1/408204) else 0) (1/408204) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node21 : Forest 33 34303 0 38685626227668133590597632 {47,127,9343,13183,15607,16381,34303} := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node22 : Forest 33 50383 0 1208925819614629174706176 {127,9343,13183,15607,16381,50383} := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node23 : Forest 33 68071 0 604462909807314587353088 {47,9343,13183,15607,16381,68071} := by
  apply verified (z := 524288) (H := 25759457) (e := 31) divs
    (fun p => if p = 47 then (1/385023) else if p = 9343 then (1/12879728) else if p = 13183 then (1/12879728) else if p = 15607 then (1/12879728) else if p = 16381 then (1/12879728) else if p = 68071 then (1/1089135) else 0) (1/12879728) [(131071,0,79228162514264337593543950336,{47,9343,13183,15607,16381,68071,131071}),(499423,0,19342813113834066795298816,{47,9343,13183,16381,68071,499423}),(524287,0,316912650057057350374175801344,{47,9343,13183,15607,16381,68071,524287})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact node24
    · exact node25
    · exact node47

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node56 : Forest 33 131071 0 9903520314283042199192993792 {47,67,127,9343,13183,15607,16381,131071} := by
  apply verified (z := 499424) (H := 12799249) (e := 19) divs
    (fun p => if p = 47 then (1/385023) else if p = 67 then (160379/111278795320) else if p = 127 then (196891/446437770240) else if p = 9343 then (1/6399624) else if p = 13183 then (1/6399624) else if p = 15607 then (1/6399624) else if p = 16381 then (1/6399624) else if p = 131071 then (1/2097135) else 0) (1/6399624) [(272287,0,316912650057057350374175801344,{47,9343,13183,15607,16381,131071,272287}),(499423,0,316912650057057350374175801344,{47,67,127,9343,13183,16381,131071,499423})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node57
    · exact node62

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node64 : Forest 33 272287 0 2417851639229258349412352 {47,9343,13183,15607,16381,272287} := by
  apply verified (z := 272288) (H := 2551636) (e := 19) divs
    (fun p => if p = 47 then (1/385023) else if p = 9343 then (2/2551635) else if p = 13183 then (2/2551635) else if p = 15607 then (1/249711) else if p = 16381 then (2/2551635) else if p = 272287 then (2/2551635) else 0) (2/2551635) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node71 : Forest 33 34303 0 604462909807314587353088 {47,9343,15607,16381,26161,34303} := by
  apply verified (z := 131072) (H := 1437542) (e := 19) divs
    (fun p => if p = 47 then (1/385023) else if p = 9343 then (2/1437541) else if p = 15607 then (1/249711) else if p = 16381 then (2/1437541) else if p = 26161 then (2/1437541) else if p = 34303 then (1/137211) else 0) (2/1437541) [(52321,0,1208925819614629174706176,{47,9343,15607,16381,34303,52321}),(131071,0,79228162514264337593543950336,{47,9343,15607,16381,26161,34303,131071})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node72
    · exact node155

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node157 : Forest 33 50383 0 18889465931478580854784 {9343,15607,16381,26161,50383} := by
  apply verified (z := 52322) (H := 942666) (e := 17) divs
    (fun p => if p = 9343 then (2/942665) else if p = 15607 then (1/249711) else if p = 16381 then (2/942665) else if p = 26161 then (2/942665) else if p = 50383 then (1/201531) else 0) (2/942665) [(52321,0,37778931862957161709568,{9343,15607,16381,50383,52321})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node158

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node165 : Forest 33 52321 0 2361183241434822606848 {47,67,9343,15607,16381,52321} := by
  apply verified (z := 52322) (H := 1056416) (e := 17) divs
    (fun p => if p = 47 then (1/385023) else if p = 67 then (2/1056415) else if p = 9343 then (2/1056415) else if p = 15607 then (1/249711) else if p = 16381 then (2/1056415) else if p = 52321 then (2/1056415) else 0) (2/1056415) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node176 : Forest 33 131071 0 154742504910672534362390528 {47,127,9781,13183,15607,16381,131071} := by
  apply verified (z := 131072) (H := 2725318) (e := 19) divs
    (fun p => if p = 47 then (1/385023) else if p = 127 then (2/2725317) else if p = 9781 then (2/2725317) else if p = 13183 then (2/2725317) else if p = 15607 then (1/249711) else if p = 16381 then (2/2725317) else if p = 131071 then (2/2725317) else 0) (2/2725317) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node181 : Forest 33 52321 0 36893488147419103232 {47,9781,15607,16381,52321} := by
  apply verified (z := 52322) (H := 820515) (e := 17) divs
    (fun p => if p = 47 then (1/385023) else if p = 9781 then (1/410257) else if p = 15607 then (1/249711) else if p = 16381 then (1/410257) else if p = 52321 then (1/410257) else 0) (1/410257) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node187 : Forest 33 34303 0 1208925819614629174706176 {127,13183,13723,15607,16381,34303} := by
  apply verified (z := 131072) (H := 1642330) (e := 19) divs
    (fun p => if p = 127 then (2/1642329) else if p = 13183 then (2/1642329) else if p = 13723 then (2/1642329) else if p = 15607 then (1/249711) else if p = 16381 then (2/1642329) else if p = 34303 then (1/137211) else 0) (2/1642329) [(131071,0,158456325028528675187087900672,{127,13183,13723,15607,16381,34303,131071})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node188

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node190 : Forest 33 68071 0 18889465931478580854784 {13183,13723,15607,16381,68071} := by
  apply verified (z := 68072) (H := 901683) (e := 17) divs
    (fun p => if p = 13183 then (1/450841) else if p = 13723 then (1/450841) else if p = 15607 then (1/249711) else if p = 16381 then (1/450841) else if p = 68071 then (1/450841) else 0) (1/450841) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node195 : Forest 33 34303 0 604462909807314587353088 {47,13183,15607,16381,18541,34303} := by
  apply verified (z := 34304) (H := 924009) (e := 17) divs
    (fun p => if p = 47 then (1/385023) else if p = 13183 then (1/462004) else if p = 15607 then (1/249711) else if p = 16381 then (1/462004) else if p = 18541 then (1/462004) else if p = 34303 then (1/137211) else 0) (1/462004) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node203 : Forest 33 34303 0 18889465931478580854784 {13723,15607,16381,26161,34303} := by
  apply verified (z := 52322) (H := 564678) (e := 17) divs
    (fun p => if p = 13723 then (2/564677) else if p = 15607 then (1/249711) else if p = 16381 then (2/564677) else if p = 26161 then (2/564677) else if p = 34303 then (1/137211) else 0) (2/564677) [(52321,0,37778931862957161709568,{13723,15607,16381,34303,52321})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node204

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node20 : Forest 34 16381 0 75557863725914323419136 {47,67,127,9343,13183,15607,16381} := by
  apply verified (z := 272288) (H := 2325733) (e := 19) divs
    (fun p => if p = 47 then (1/385023) else if p = 67 then (1/1162866) else if p = 127 then (1/1162866) else if p = 9343 then (1/1162866) else if p = 13183 then (1/1162866) else if p = 15607 then (1/249711) else if p = 16381 then (1/1162866) else 0) (1/1162866) [(34303,0,38685626227668133590597632,{47,127,9343,13183,15607,16381,34303}),(50383,0,1208925819614629174706176,{127,9343,13183,15607,16381,50383}),(68071,0,604462909807314587353088,{47,9343,13183,15607,16381,68071}),(131071,0,9903520314283042199192993792,{47,67,127,9343,13183,15607,16381,131071}),(272287,0,2417851639229258349412352,{47,9343,13183,15607,16381,272287})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact node21
    · exact node22
    · exact node23
    · exact node56
    · exact node64

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node65 : Forest 34 34303 0 19342813113834066795298816 {47,127,8191,9343,13183,15607,34303} := by
  apply verified (z := 34304) (H := 878211) (e := 17) divs
    (fun p => if p = 47 then (1/385023) else if p = 127 then (1/439105) else if p = 8191 then (1/131055) else if p = 9343 then (1/439105) else if p = 13183 then (1/439105) else if p = 15607 then (1/249711) else if p = 34303 then (1/137211) else 0) (1/439105) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node67 : Forest 34 34303 0 4835703278458516698824704 {47,127,1951,9343,13183,16381,34303} := by
  apply verified (z := 34304) (H := 829223) (e := 17) divs
    (fun p => if p = 47 then (1/385023) else if p = 127 then (1/414611) else if p = 1951 then (1/124863) else if p = 9343 then (1/414611) else if p = 13183 then (1/414611) else if p = 16381 then (1/414611) else if p = 34303 then (1/137211) else 0) (1/414611) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node70 : Forest 34 26161 0 1180591620717411303424 {47,67,9343,15607,16381,26161} := by
  apply verified (z := 52322) (H := 702056) (e := 17) divs
    (fun p => if p = 47 then (2/702055) else if p = 67 then (2/702055) else if p = 9343 then (2/702055) else if p = 15607 then (1/249711) else if p = 16381 then (2/702055) else if p = 26161 then (2/702055) else 0) (2/702055) [(34303,0,604462909807314587353088,{47,9343,15607,16381,26161,34303}),(50383,0,18889465931478580854784,{9343,15607,16381,26161,50383}),(52321,0,2361183241434822606848,{47,67,9343,15607,16381,52321})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact node71
    · exact node157
    · exact node165

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node166 : Forest 34 34303 0 302231454903657293676544 {47,103,127,9343,15607,16381,34303} := by
  apply verified (z := 34304) (H := 681327) (e := 17) divs
    (fun p => if p = 47 then (1/340663) else if p = 103 then (1/105471) else if p = 127 then (1/340663) else if p = 9343 then (1/340663) else if p = 15607 then (1/249711) else if p = 16381 then (1/340663) else if p = 34303 then (1/137211) else 0) (1/340663) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node168 : Forest 34 34303 0 302231454903657293676544 {47,8191,9343,15607,26161,34303} := by
  apply verified (z := 34304) (H := 450115) (e := 17) divs
    (fun p => if p = 47 then (1/225057) else if p = 8191 then (1/131055) else if p = 9343 then (1/225057) else if p = 15607 then (1/225057) else if p = 26161 then (1/26160) else if p = 34303 then (1/137211) else 0) (1/225057) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node171 : Forest 34 34303 0 75557863725914323419136 {47,1951,9343,16381,26161,34303} := by
  apply verified (z := 34304) (H := 435288) (e := 17) divs
    (fun p => if p = 47 then (2/435287) else if p = 1951 then (1/124863) else if p = 9343 then (2/435287) else if p = 16381 then (2/435287) else if p = 26161 then (1/26160) else if p = 34303 then (1/137211) else 0) (2/435287) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node175 : Forest 34 16381 0 1180591620717411303424 {47,127,9781,13183,15607,16381} := by
  apply verified (z := 131072) (H := 1656925) (e := 19) divs
    (fun p => if p = 47 then (1/385023) else if p = 127 then (1/828462) else if p = 9781 then (1/828462) else if p = 13183 then (1/828462) else if p = 15607 then (1/249711) else if p = 16381 then (1/828462) else 0) (1/828462) [(131071,0,154742504910672534362390528,{47,127,9781,13183,15607,16381,131071})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node176

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node180 : Forest 34 26161 0 18446744073709551616 {47,9781,15607,16381,26161} := by
  apply verified (z := 52322) (H := 566639) (e := 17) divs
    (fun p => if p = 47 then (1/283319) else if p = 9781 then (1/283319) else if p = 15607 then (1/249711) else if p = 16381 then (1/283319) else if p = 26161 then (1/283319) else 0) (1/283319) [(52321,0,36893488147419103232,{47,9781,15607,16381,52321})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node181

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node186 : Forest 34 16381 0 2361183241434822606848 {67,127,13183,13723,15607,16381} := by
  apply verified (z := 68072) (H := 747579) (e := 17) divs
    (fun p => if p = 67 then (237646/50888755827) else if p = 127 then (1/373789) else if p = 13183 then (1/373789) else if p = 13723 then (1/373789) else if p = 15607 then (1/249711) else if p = 16381 then (1/373789) else 0) (1/373789) [(34303,0,1208925819614629174706176,{127,13183,13723,15607,16381,34303}),(68071,0,18889465931478580854784,{13183,13723,15607,16381,68071})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node187
    · exact node190

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node194 : Forest 34 18541 0 1180591620717411303424 {47,67,13183,15607,16381,18541} := by
  apply verified (z := 34304) (H := 1656555) (e := 17) divs
    (fun p => if p = 47 then (803086/20865125907) else if p = 67 then (1/828277) else if p = 13183 then (1/828277) else if p = 15607 then (1/249711) else if p = 16381 then (1/828277) else if p = 18541 then (1/828277) else 0) (1/828277) [(34303,0,604462909807314587353088,{47,13183,15607,16381,18541,34303})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node195

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node202 : Forest 34 26161 0 36893488147419103232 {67,13723,15607,16381,26161} := by
  apply verified (z := 34304) (H := 384060) (e := 17) divs
    (fun p => if p = 67 then (2/384059) else if p = 13723 then (2/384059) else if p = 15607 then (2/384059) else if p = 16381 then (2/384059) else if p = 26161 then (1/26160) else 0) (2/384059) [(34303,0,18889465931478580854784,{13723,15607,16381,26161,34303})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node203

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node219 : Forest 34 16381 0 37778931862957161709568 {127,2143,9343,11467,13183,16381} := by
  apply verified (z := 16382) (H := 949748) (e := 17) divs
    (fun p => if p = 127 then (2/949747) else if p = 2143 then (2/949747) else if p = 9343 then (2/949747) else if p = 11467 then (2/949747) else if p = 13183 then (2/949747) else if p = 16381 then (2/949747) else 0) (2/949747) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node223 : Forest 34 16381 0 18889465931478580854784 {47,2143,9343,13183,15493,16381} := by
  apply verified (z := 16382) (H := 617522) (e := 17) divs
    (fun p => if p = 47 then (2/617521) else if p = 2143 then (2/617521) else if p = 9343 then (2/617521) else if p = 13183 then (2/617521) else if p = 15493 then (2/617521) else if p = 16381 then (2/617521) else 0) (2/617521) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node19 : Forest 35 15607 0 37778931862957161709568 {47,67,127,8191,9343,13183,15607} := by
  apply verified (z := 34304) (H := 1679310) (e := 17) divs
    (fun p => if p = 47 then (5522186722/479932901400555) else if p = 67 then (1611239/57155281815) else if p = 127 then (2/1679309) else if p = 8191 then (1/131055) else if p = 9343 then (2/1679309) else if p = 13183 then (2/1679309) else if p = 15607 then (1/249711) else 0) (2/1679309) [(16381,0,75557863725914323419136,{47,67,127,9343,13183,15607,16381}),(34303,0,19342813113834066795298816,{47,127,8191,9343,13183,15607,34303})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node20
    · exact node65

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node66 : Forest 35 16381 0 9444732965739290427392 {47,67,127,1951,9343,13183,16381} := by
  apply verified (z := 34304) (H := 539458) (e := 17) divs
    (fun p => if p = 47 then (720634342/51390812767005) else if p = 67 then (157129/6120139665) else if p = 127 then (2/539457) else if p = 1951 then (1/124863) else if p = 9343 then (2/539457) else if p = 13183 then (2/539457) else if p = 16381 then (2/539457) else 0) (2/539457) [(34303,0,4835703278458516698824704,{47,127,1951,9343,13183,16381,34303})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node67

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node69 : Forest 35 16381 0 590295810358705651712 {47,67,103,127,9343,15607,16381} := by
  apply verified (z := 34304) (H := 472706) (e := 17) divs
    (fun p => if p = 47 then (11725225/905419280043) else if p = 67 then (2884/107826519) else if p = 103 then (1/105471) else if p = 127 then (2/472705) else if p = 9343 then (2/472705) else if p = 15607 then (2/472705) else if p = 16381 then (2/472705) else 0) (2/472705) [(26161,0,1180591620717411303424,{47,67,9343,15607,16381,26161}),(34303,0,302231454903657293676544,{47,103,127,9343,15607,16381,34303})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node70
    · exact node166

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node167 : Forest 35 26161 0 590295810358705651712 {47,67,8191,9343,15607,26161} := by
  apply verified (z := 34304) (H := 1016823) (e := 17) divs
    (fun p => if p = 47 then (483220/12807381501) else if p = 67 then (1/508411) else if p = 8191 then (1/131055) else if p = 9343 then (1/508411) else if p = 15607 then (1/249711) else if p = 26161 then (1/26160) else 0) (1/508411) [(34303,0,302231454903657293676544,{47,8191,9343,15607,26161,34303})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node168

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node170 : Forest 35 26161 0 147573952589676412928 {47,67,1951,9343,16381,26161} := by
  apply verified (z := 34304) (H := 330465) (e := 17) divs
    (fun p => if p = 47 then (140041/4162359312) else if p = 67 then (1/165232) else if p = 1951 then (1/124863) else if p = 9343 then (1/165232) else if p = 16381 then (1/165232) else if p = 26161 then (1/26160) else 0) (1/165232) [(34303,0,75557863725914323419136,{47,1951,9343,16381,26161,34303})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node171

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node174 : Forest 35 15607 0 590295810358705651712 {47,127,8191,9781,13183,15607} := by
  apply verified (z := 16382) (H := 469582) (e := 17) divs
    (fun p => if p = 47 then (2/469581) else if p = 127 then (2/469581) else if p = 8191 then (1/131055) else if p = 9781 then (2/469581) else if p = 13183 then (2/469581) else if p = 15607 then (2/469581) else 0) (2/469581) [(16381,0,1180591620717411303424,{47,127,9781,13183,15607,16381})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node175

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node177 : Forest 35 16381 0 147573952589676412928 {47,127,1951,9781,13183,16381} := by
  apply verified (z := 16382) (H := 453468) (e := 17) divs
    (fun p => if p = 47 then (2/453467) else if p = 127 then (2/453467) else if p = 1951 then (1/124863) else if p = 9781 then (2/453467) else if p = 13183 then (2/453467) else if p = 16381 then (2/453467) else 0) (2/453467) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node179 : Forest 35 16381 0 9223372036854775808 {47,103,127,9781,15607,16381} := by
  apply verified (z := 26162) (H := 400045) (e := 17) divs
    (fun p => if p = 47 then (1/200022) else if p = 103 then (1/105471) else if p = 127 then (1/200022) else if p = 9781 then (1/200022) else if p = 15607 then (1/200022) else if p = 16381 then (1/200022) else 0) (1/200022) [(26161,0,18446744073709551616,{47,9781,15607,16381,26161})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node180

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node185 : Forest 35 15607 0 1180591620717411303424 {67,127,8191,13183,13723,15607} := by
  apply verified (z := 16382) (H := 349207) (e := 17) divs
    (fun p => if p = 67 then (1/17151) else if p = 127 then (1/174603) else if p = 8191 then (1/131055) else if p = 13183 then (1/174603) else if p = 13723 then (1/174603) else if p = 15607 then (1/174603) else 0) (1/174603) [(16381,0,2361183241434822606848,{67,127,13183,13723,15607,16381})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node186

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node191 : Forest 35 16381 0 295147905179352825856 {67,127,1951,13183,13723,16381} := by
  apply verified (z := 16382) (H := 340217) (e := 17) divs
    (fun p => if p = 67 then (1/17151) else if p = 127 then (1/170108) else if p = 1951 then (1/124863) else if p = 13183 then (1/170108) else if p = 13723 then (1/170108) else if p = 16381 then (1/170108) else 0) (1/170108) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node193 : Forest 35 16381 0 590295810358705651712 {47,67,73,127,13183,15607,16381} := by
  apply verified (z := 18542) (H := 1068316) (e := 17) divs
    (fun p => if p = 47 then (1/385023) else if p = 67 then (1/17151) else if p = 73 then (110461/4401813905) else if p = 127 then (2/1068315) else if p = 13183 then (2/1068315) else if p = 15607 then (1/249711) else if p = 16381 then (2/1068315) else 0) (2/1068315) [(18541,0,1180591620717411303424,{47,67,13183,15607,16381,18541})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node194

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node196 : Forest 35 18541 0 590295810358705651712 {47,67,8191,13183,15607,18541} := by
  apply verified (z := 18542) (H := 299676) (e := 17) divs
    (fun p => if p = 47 then (2/299675) else if p = 67 then (1/17151) else if p = 8191 then (1/131055) else if p = 13183 then (2/299675) else if p = 15607 then (2/299675) else if p = 18541 then (2/299675) else 0) (2/299675) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node198 : Forest 35 18541 0 147573952589676412928 {47,67,1951,13183,16381,18541} := by
  apply verified (z := 18542) (H := 293031) (e := 17) divs
    (fun p => if p = 47 then (1/146515) else if p = 67 then (1/17151) else if p = 1951 then (1/124863) else if p = 13183 then (1/146515) else if p = 16381 then (1/146515) else if p = 18541 then (1/146515) else 0) (1/146515) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node201 : Forest 35 16381 0 18446744073709551616 {67,103,127,13723,15607,16381} := by
  apply verified (z := 26162) (H := 309235) (e := 17) divs
    (fun p => if p = 67 then (1/17151) else if p = 103 then (1/105471) else if p = 127 then (1/154617) else if p = 13723 then (1/154617) else if p = 15607 then (1/154617) else if p = 16381 then (1/154617) else 0) (1/154617) [(26161,0,36893488147419103232,{67,13723,15607,16381,26161})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node202

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node208 : Forest 35 18541 0 9223372036854775808 {47,67,103,15607,16381,18541} := by
  apply verified (z := 18542) (H := 269754) (e := 17) divs
    (fun p => if p = 47 then (2/269753) else if p = 67 then (1/17151) else if p = 103 then (1/105471) else if p = 15607 then (2/269753) else if p = 16381 then (2/269753) else if p = 18541 then (2/269753) else 0) (2/269753) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node218 : Forest 35 13183 0 18889465931478580854784 {127,2143,8191,9343,11467,13183} := by
  apply verified (z := 16382) (H := 387761) (e := 17) divs
    (fun p => if p = 127 then (1/193880) else if p = 2143 then (1/193880) else if p = 8191 then (1/131055) else if p = 9343 then (1/193880) else if p = 11467 then (1/193880) else if p = 13183 then (1/193880) else 0) (1/193880) [(16381,0,37778931862957161709568,{127,2143,9343,11467,13183,16381})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node219

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node220 : Forest 35 16381 0 295147905179352825856 {103,127,2143,9343,11467,16381} := by
  apply verified (z := 16382) (H := 1017270) (e := 17) divs
    (fun p => if p = 103 then (991109/13305878520) else if p = 127 then (2/1017269) else if p = 2143 then (2/1017269) else if p = 9343 then (2/1017269) else if p = 11467 then (2/1017269) else if p = 16381 then (2/1017269) else 0) (2/1017269) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node222 : Forest 35 15493 0 9444732965739290427392 {47,2143,8191,9343,13183,15493} := by
  apply verified (z := 16382) (H := 317931) (e := 17) divs
    (fun p => if p = 47 then (1/158965) else if p = 2143 then (1/158965) else if p = 8191 then (1/131055) else if p = 9343 then (1/158965) else if p = 13183 then (1/158965) else if p = 15493 then (1/158965) else 0) (1/158965) [(16381,0,18889465931478580854784,{47,2143,9343,13183,15493,16381})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node223

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node224 : Forest 35 16381 0 9444732965739290427392 {47,61,127,2143,9343,13183,16381} := by
  apply verified (z := 16382) (H := 347996) (e := 17) divs
    (fun p => if p = 47 then (2/347995) else if p = 61 then (1/15615) else if p = 127 then (2/347995) else if p = 2143 then (2/347995) else if p = 9343 then (2/347995) else if p = 13183 then (2/347995) else if p = 16381 then (2/347995) else 0) (2/347995) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node229 : Forest 35 16381 0 295147905179352825856 {73,127,2143,11467,13183,16381} := by
  apply verified (z := 16382) (H := 804654) (e := 17) divs
    (fun p => if p = 73 then (786113/7459133310) else if p = 127 then (2/804653) else if p = 2143 then (2/804653) else if p = 11467 then (2/804653) else if p = 13183 then (2/804653) else if p = 16381 then (2/804653) else 0) (2/804653) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node232 : Forest 35 15493 0 295147905179352825856 {2143,8191,13183,13723,15493} := by
  apply verified (z := 15494) (H := 656384) (e := 17) divs
    (fun p => if p = 2143 then (2/656383) else if p = 8191 then (1/8190) else if p = 13183 then (2/656383) else if p = 13723 then (2/656383) else if p = 15493 then (2/656383) else 0) (2/656383) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node18 : Forest 36 13183 0 4722366482869645213696 {47,67,127,1951,8191,9343,13183} := by
  apply verified (z := 16382) (H := 311517) (e := 17) divs
    (fun p => if p = 47 then (1/155758) else if p = 67 then (1/17151) else if p = 127 then (1/155758) else if p = 1951 then (1/124863) else if p = 8191 then (1/131055) else if p = 9343 then (1/155758) else if p = 13183 then (1/155758) else 0) (1/155758) [(15607,0,37778931862957161709568,{47,67,127,8191,9343,13183,15607}),(16381,0,9444732965739290427392,{47,67,127,1951,9343,13183,16381})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node19
    · exact node66

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node68 : Forest 36 15607 0 295147905179352825856 {47,67,103,127,8191,9343,15607} := by
  apply verified (z := 26162) (H := 288031) (e := 17) divs
    (fun p => if p = 47 then (1/144015) else if p = 67 then (1/17151) else if p = 103 then (1/105471) else if p = 127 then (1/144015) else if p = 8191 then (1/131055) else if p = 9343 then (1/144015) else if p = 15607 then (1/144015) else 0) (1/144015) [(16381,0,590295810358705651712,{47,67,103,127,9343,15607,16381}),(26161,0,590295810358705651712,{47,67,8191,9343,15607,26161})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node69
    · exact node167

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node169 : Forest 36 16381 0 73786976294838206464 {47,67,103,127,1951,9343,16381} := by
  apply verified (z := 26162) (H := 282557) (e := 17) divs
    (fun p => if p = 47 then (1/141278) else if p = 67 then (1/17151) else if p = 103 then (1/105471) else if p = 127 then (1/141278) else if p = 1951 then (1/124863) else if p = 9343 then (1/141278) else if p = 16381 then (1/141278) else 0) (1/141278) [(26161,0,147573952589676412928,{47,67,1951,9343,16381,26161})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node170

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node173 : Forest 36 13183 0 73786976294838206464 {47,127,1951,8191,9781,13183} := by
  apply verified (z := 16382) (H := 268014) (e := 17) divs
    (fun p => if p = 47 then (2/268013) else if p = 127 then (2/268013) else if p = 1951 then (1/124863) else if p = 8191 then (1/131055) else if p = 9781 then (2/268013) else if p = 13183 then (2/268013) else 0) (2/268013) [(15607,0,590295810358705651712,{47,127,8191,9781,13183,15607}),(16381,0,147573952589676412928,{47,127,1951,9781,13183,16381})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node174
    · exact node177

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node178 : Forest 36 15607 0 4611686018427387904 {47,103,127,8191,9781,15607} := by
  apply verified (z := 16382) (H := 248409) (e := 17) divs
    (fun p => if p = 47 then (1/124204) else if p = 103 then (27781/406147080) else if p = 127 then (1/124204) else if p = 8191 then (1/124204) else if p = 9781 then (1/124204) else if p = 15607 then (1/124204) else 0) (1/124204) [(16381,0,9223372036854775808,{47,103,127,9781,15607,16381})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node179

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node182 : Forest 36 16381 0 1152921504606846976 {47,103,127,1951,9781,16381} := by
  apply verified (z := 16382) (H := 243825) (e := 17) divs
    (fun p => if p = 47 then (1/121912) else if p = 103 then (3401/49831530) else if p = 127 then (1/121912) else if p = 1951 then (1/121912) else if p = 9781 then (1/121912) else if p = 16381 then (1/121912) else 0) (1/121912) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node184 : Forest 36 13723 0 147573952589676412928 {67,127,1951,8191,13183,13723} := by
  apply verified (z := 16382) (H := 223955) (e := 17) divs
    (fun p => if p = 67 then (1/17151) else if p = 127 then (1/111977) else if p = 1951 then (1/111977) else if p = 8191 then (1/111977) else if p = 13183 then (1/111977) else if p = 13723 then (1/111977) else 0) (1/111977) [(15607,0,1180591620717411303424,{67,127,8191,13183,13723,15607}),(16381,0,295147905179352825856,{67,127,1951,13183,13723,16381})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node185
    · exact node191

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node192 : Forest 36 15607 0 295147905179352825856 {47,67,73,127,8191,13183,15607} := by
  apply verified (z := 18542) (H := 240126) (e := 17) divs
    (fun p => if p = 47 then (2/240125) else if p = 67 then (1/17151) else if p = 73 then (165959/8904555375) else if p = 127 then (2/240125) else if p = 8191 then (2/240125) else if p = 13183 then (2/240125) else if p = 15607 then (2/240125) else 0) (2/240125) [(16381,0,590295810358705651712,{47,67,73,127,13183,15607,16381}),(18541,0,590295810358705651712,{47,67,8191,13183,15607,18541})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node193
    · exact node196

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node197 : Forest 36 16381 0 73786976294838206464 {47,67,73,127,1951,13183,16381} := by
  apply verified (z := 18542) (H := 236309) (e := 17) divs
    (fun p => if p = 47 then (1/118154) else if p = 67 then (1/17151) else if p = 73 then (81071/4381504782) else if p = 127 then (1/118154) else if p = 1951 then (1/118154) else if p = 13183 then (1/118154) else if p = 16381 then (1/118154) else 0) (1/118154) [(18541,0,147573952589676412928,{47,67,1951,13183,16381,18541})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node198

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node200 : Forest 36 15607 0 9223372036854775808 {67,103,127,8191,13723,15607} := by
  apply verified (z := 16382) (H := 210100) (e := 17) divs
    (fun p => if p = 67 then (1/17151) else if p = 103 then (61313/916031640) else if p = 127 then (2/210099) else if p = 8191 then (2/210099) else if p = 13723 then (2/210099) else if p = 15607 then (2/210099) else 0) (2/210099) [(16381,0,18446744073709551616,{67,103,127,13723,15607,16381})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node201

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node205 : Forest 36 16381 0 2305843009213693952 {67,103,127,1951,13723,16381} := by
  apply verified (z := 16382) (H := 206812) (e := 17) divs
    (fun p => if p = 67 then (1/17151) else if p = 103 then (60217/901695960) else if p = 127 then (2/206811) else if p = 1951 then (2/206811) else if p = 13723 then (2/206811) else if p = 16381 then (2/206811) else 0) (2/206811) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node207 : Forest 36 16381 0 4611686018427387904 {47,67,73,103,127,15607,16381} := by
  apply verified (z := 18542) (H := 222545) (e := 17) divs
    (fun p => if p = 47 then (1/111272) else if p = 67 then (1/17151) else if p = 73 then (1/74751) else if p = 103 then (253254877/4028627403960) else if p = 127 then (12556/923997111) else if p = 15607 then (1/111272) else if p = 16381 then (1/111272) else 0) (1/111272) [(18541,0,9223372036854775808,{47,67,103,15607,16381,18541})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node208

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node217 : Forest 36 11467 0 147573952589676412928 {103,127,2143,8191,9343,11467} := by
  apply verified (z := 16382) (H := 223466) (e := 17) divs
    (fun p => if p = 103 then (39461/584584440) else if p = 127 then (2/223465) else if p = 2143 then (2/223465) else if p = 8191 then (2/223465) else if p = 9343 then (2/223465) else if p = 11467 then (2/223465) else 0) (2/223465) [(13183,0,18889465931478580854784,{127,2143,8191,9343,11467,13183}),(16381,0,295147905179352825856,{103,127,2143,9343,11467,16381})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node218
    · exact node220

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node221 : Forest 36 13183 0 4722366482869645213696 {47,61,127,2143,8191,9343,13183} := by
  apply verified (z := 16382) (H := 236411) (e := 17) divs
    (fun p => if p = 47 then (1/118205) else if p = 61 then (1/15615) else if p = 127 then (1/118205) else if p = 2143 then (1/118205) else if p = 8191 then (1/118205) else if p = 9343 then (1/118205) else if p = 13183 then (1/118205) else 0) (1/118205) [(15493,0,9444732965739290427392,{47,2143,8191,9343,13183,15493}),(16381,0,9444732965739290427392,{47,61,127,2143,9343,13183,16381})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node222
    · exact node224

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node225 : Forest 36 15493 0 73786976294838206464 {47,103,2143,8191,9343,15493} := by
  apply verified (z := 15494) (H := 198360) (e := 17) divs
    (fun p => if p = 47 then (2/198359) else if p = 103 then (2/198359) else if p = 2143 then (2/198359) else if p = 8191 then (1/8190) else if p = 9343 then (2/198359) else if p = 15493 then (2/198359) else 0) (2/198359) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node226 : Forest 36 16381 0 73786976294838206464 {47,61,103,127,2143,9343,16381} := by
  apply verified (z := 16382) (H := 219350) (e := 17) divs
    (fun p => if p = 47 then (2/219349) else if p = 61 then (1/15615) else if p = 103 then (193189/2869084920) else if p = 127 then (2/219349) else if p = 2143 then (2/219349) else if p = 9343 then (2/219349) else if p = 16381 then (2/219349) else 0) (2/219349) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node228 : Forest 36 13183 0 147573952589676412928 {73,127,2143,8191,11467,13183} := by
  apply verified (z := 16382) (H := 190326) (e := 17) divs
    (fun p => if p = 73 then (34357/352862550) else if p = 127 then (2/190325) else if p = 2143 then (2/190325) else if p = 8191 then (2/190325) else if p = 11467 then (2/190325) else if p = 13183 then (2/190325) else 0) (2/190325) [(16381,0,295147905179352825856,{73,127,2143,11467,13183,16381})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node229

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node231 : Forest 36 13723 0 147573952589676412928 {61,127,2143,8191,13183,13723} := by
  apply verified (z := 15494) (H := 534526) (e := 17) divs
    (fun p => if p = 61 then (1/15615) else if p = 127 then (2/534525) else if p = 2143 then (2/534525) else if p = 8191 then (1/8190) else if p = 13183 then (2/534525) else if p = 13723 then (2/534525) else 0) (2/534525) [(15493,0,295147905179352825856,{2143,8191,13183,13723,15493})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node232

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node233 : Forest 36 15493 0 73786976294838206464 {47,73,2143,8191,13183,15493} := by
  apply verified (z := 15494) (H := 171806) (e := 17) divs
    (fun p => if p = 47 then (2/171805) else if p = 73 then (1/74751) else if p = 2143 then (2/171805) else if p = 8191 then (1/8190) else if p = 13183 then (2/171805) else if p = 15493 then (2/171805) else 0) (2/171805) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node234 : Forest 36 16381 0 73786976294838206464 {47,61,73,127,2143,13183,16381} := by
  apply verified (z := 16382) (H := 190421) (e := 17) divs
    (fun p => if p = 47 then (1/95210) else if p = 61 then (1/15615) else if p = 73 then (4297/44129835) else if p = 127 then (1/95210) else if p = 2143 then (1/95210) else if p = 13183 then (1/95210) else if p = 16381 then (1/95210) else 0) (1/95210) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node17 : Forest 37 9343 0 36893488147419103232 {47,67,103,127,1951,8191,9343} := by
  apply verified (z := 16382) (H := 204274) (e := 17) divs
    (fun p => if p = 47 then (2/204273) else if p = 67 then (1/17151) else if p = 103 then (59371/890630280) else if p = 127 then (2/204273) else if p = 1951 then (2/204273) else if p = 8191 then (2/204273) else if p = 9343 then (2/204273) else 0) (2/204273) [(13183,0,4722366482869645213696,{47,67,127,1951,8191,9343,13183}),(15607,0,295147905179352825856,{47,67,103,127,8191,9343,15607}),(16381,0,73786976294838206464,{47,67,103,127,1951,9343,16381})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact node18
    · exact node68
    · exact node169

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node172 : Forest 37 9781 0 576460752303423488 {47,103,127,1951,8191,9781} := by
  apply verified (z := 16382) (H := 177711) (e := 17) divs
    (fun p => if p = 47 then (1/88855) else if p = 103 then (3031/46488936) else if p = 127 then (1/88855) else if p = 1951 then (1/88855) else if p = 8191 then (1/88855) else if p = 9781 then (1/88855) else 0) (1/88855) [(13183,0,73786976294838206464,{47,127,1951,8191,9781,13183}),(15607,0,4611686018427387904,{47,103,127,8191,9781,15607}),(16381,0,1152921504606846976,{47,103,127,1951,9781,16381})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact node173
    · exact node178
    · exact node182

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node183 : Forest 37 13183 0 36893488147419103232 {47,67,73,127,1951,8191,13183} := by
  apply verified (z := 16382) (H := 178956) (e := 17) divs
    (fun p => if p = 47 then (2/178955) else if p = 67 then (1/17151) else if p = 73 then (32083/331782570) else if p = 127 then (2/178955) else if p = 1951 then (2/178955) else if p = 8191 then (2/178955) else if p = 13183 then (2/178955) else 0) (2/178955) [(13723,0,147573952589676412928,{67,127,1951,8191,13183,13723}),(15607,0,295147905179352825856,{47,67,73,127,8191,13183,15607}),(16381,0,73786976294838206464,{47,67,73,127,1951,13183,16381})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact node184
    · exact node192
    · exact node197

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node199 : Forest 37 13723 0 1152921504606846976 {67,103,127,1951,8191,13723} := by
  apply verified (z := 16382) (H := 157206) (e := 17) divs
    (fun p => if p = 67 then (1/17151) else if p = 103 then (26209/411248280) else if p = 127 then (2/157205) else if p = 1951 then (2/157205) else if p = 8191 then (2/157205) else if p = 13723 then (2/157205) else 0) (2/157205) [(15607,0,9223372036854775808,{67,103,127,8191,13723,15607}),(16381,0,2305843009213693952,{67,103,127,1951,13723,16381})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node200
    · exact node205

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node206 : Forest 37 15607 0 2305843009213693952 {47,67,73,103,127,8191,15607} := by
  apply verified (z := 16382) (H := 170949) (e := 17) divs
    (fun p => if p = 47 then (1/85474) else if p = 67 then (1/17151) else if p = 73 then (7448459/172730987640) else if p = 103 then (1/85474) else if p = 127 then (36197/558999960) else if p = 8191 then (1/85474) else if p = 15607 then (1/85474) else 0) (1/85474) [(16381,0,4611686018427387904,{47,67,73,103,127,15607,16381})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node207

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node209 : Forest 37 16381 0 576460752303423488 {47,67,73,103,127,1951,16381} := by
  apply verified (z := 16382) (H := 169006) (e := 17) divs
    (fun p => if p = 47 then (2/169005) else if p = 67 then (1/17151) else if p = 73 then (393961/9107611848) else if p = 103 then (2/169005) else if p = 127 then (9523/147372360) else if p = 1951 then (2/169005) else if p = 16381 then (2/169005) else 0) (2/169005) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node211 : Forest 37 13183 0 576460752303423488 {47,67,127,1951,9343,13183} := by
  apply verified (z := 13184) (H := 150090) (e := 17) divs
    (fun p => if p = 47 then (2/150089) else if p = 67 then (1/17151) else if p = 127 then (2/150089) else if p = 1951 then (1/7803) else if p = 9343 then (2/150089) else if p = 13183 then (2/150089) else 0) (2/150089) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node216 : Forest 37 9343 0 36893488147419103232 {47,61,103,127,2143,8191,9343} := by
  apply verified (z := 16382) (H := 169058) (e := 17) divs
    (fun p => if p = 47 then (2/169057) else if p = 61 then (1/15615) else if p = 103 then (142897/2211265560) else if p = 127 then (2/169057) else if p = 2143 then (2/169057) else if p = 8191 then (2/169057) else if p = 9343 then (2/169057) else 0) (2/169057) [(11467,0,147573952589676412928,{103,127,2143,8191,9343,11467}),(13183,0,4722366482869645213696,{47,61,127,2143,8191,9343,13183}),(15493,0,73786976294838206464,{47,103,2143,8191,9343,15493}),(16381,0,73786976294838206464,{47,61,103,127,2143,9343,16381})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact node217
    · exact node221
    · exact node225
    · exact node226

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node227 : Forest 37 11467 0 1152921504606846976 {73,103,127,2143,8191,11467} := by
  apply verified (z := 13184) (H := 419582) (e := 17) divs
    (fun p => if p = 73 then (1937393/47364916680) else if p = 103 then (1/105471) else if p = 127 then (30797/459853560) else if p = 2143 then (2/419581) else if p = 8191 then (1/8190) else if p = 11467 then (2/419581) else 0) (2/419581) [(13183,0,147573952589676412928,{73,127,2143,8191,11467,13183})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node228

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node230 : Forest 37 13183 0 36893488147419103232 {47,61,73,127,2143,8191,13183} := by
  apply verified (z := 16382) (H := 151339) (e := 17) divs
    (fun p => if p = 47 then (1/75669) else if p = 61 then (1/15615) else if p = 73 then (22133/233817210) else if p = 127 then (1/75669) else if p = 2143 then (1/75669) else if p = 8191 then (1/75669) else if p = 13183 then (1/75669) else 0) (1/75669) [(13723,0,147573952589676412928,{61,127,2143,8191,13183,13723}),(15493,0,73786976294838206464,{47,73,2143,8191,13183,15493}),(16381,0,73786976294838206464,{47,61,73,127,2143,13183,16381})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact node231
    · exact node233
    · exact node234

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node235 : Forest 37 13723 0 1152921504606846976 {61,103,127,2143,8191,13723} := by
  apply verified (z := 13724) (H := 399560) (e := 17) divs
    (fun p => if p = 61 then (1/15615) else if p = 103 then (1/105471) else if p = 127 then (30797/459853560) else if p = 2143 then (2/399559) else if p = 8191 then (1/8190) else if p = 13723 then (2/399559) else 0) (2/399559) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node15 : Forest 38 2143 0 1125899906842624 {47,73,103,127,1951,2143} := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node16 : Forest 38 8191 0 288230376151711744 {47,67,73,103,127,1951,8191} := by
  apply verified (z := 16382) (H := 137493) (e := 17) divs
    (fun p => if p = 47 then (1/68746) else if p = 67 then (1/17151) else if p = 73 then (6386231/138926041560) else if p = 103 then (1/68746) else if p = 127 then (27833/449598840) else if p = 1951 then (1/68746) else if p = 8191 then (1/68746) else 0) (1/68746) [(9343,0,36893488147419103232,{47,67,103,127,1951,8191,9343}),(9781,0,576460752303423488,{47,103,127,1951,8191,9781}),(13183,0,36893488147419103232,{47,67,73,127,1951,8191,13183}),(13723,0,1152921504606846976,{67,103,127,1951,8191,13723}),(15607,0,2305843009213693952,{47,67,73,103,127,8191,15607}),(16381,0,576460752303423488,{47,67,73,103,127,1951,16381})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact node17
    · exact node172
    · exact node183
    · exact node199
    · exact node206
    · exact node209

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node210 : Forest 38 9343 0 4503599627370496 {47,67,103,127,1951,9343} := by
  apply verified (z := 13184) (H := 116845) (e := 17) divs
    (fun p => if p = 47 then (1/58422) else if p = 67 then (1/17151) else if p = 103 then (2519/42453320) else if p = 127 then (1/58422) else if p = 1951 then (1/7803) else if p = 9343 then (1/58422) else 0) (1/58422) [(13183,0,576460752303423488,{47,67,127,1951,9343,13183})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node211

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node212 : Forest 38 9781 0 70368744177664 {47,103,127,1951,9781} := by
  apply verified (z := 9782) (H := 302483) (e := 17) divs
    (fun p => if p = 47 then (1/151241) else if p = 103 then (1/6591) else if p = 127 then (1/151241) else if p = 1951 then (1/7803) else if p = 9781 then (1/151241) else 0) (1/151241) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node213 : Forest 38 13183 0 4503599627370496 {47,67,73,127,1951,13183} := by
  apply verified (z := 13184) (H := 321286) (e := 17) divs
    (fun p => if p = 47 then (20026189/454093295310) else if p = 67 then (1/17151) else if p = 73 then (20183/198554130) else if p = 127 then (2/321285) else if p = 1951 then (1/7803) else if p = 13183 then (2/321285) else 0) (2/321285) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node215 : Forest 38 8191 0 288230376151711744 {47,61,73,103,127,2143,8191} := by
  apply verified (z := 13724) (H := 120588) (e := 17) divs
    (fun p => if p = 47 then (2/120587) else if p = 61 then (1/15615) else if p = 73 then (2/120587) else if p = 103 then (2/120587) else if p = 127 then (102047/1117841490) else if p = 2143 then (2/120587) else if p = 8191 then (1/8190) else 0) (2/120587) [(9343,0,36893488147419103232,{47,61,103,127,2143,8191,9343}),(11467,0,1152921504606846976,{73,103,127,2143,8191,11467}),(13183,0,36893488147419103232,{47,61,73,127,2143,8191,13183}),(13723,0,1152921504606846976,{61,103,127,2143,8191,13723})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact node216
    · exact node227
    · exact node230
    · exact node235

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node236 : Forest 38 9343 0 4503599627370496 {47,61,103,127,2143,9343} := by
  apply verified (z := 9344) (H := 309104) (e := 17) divs
    (fun p => if p = 47 then (237013325/4575529922418) else if p = 61 then (293611/2394311838) else if p = 103 then (1/6591) else if p = 127 then (2/309103) else if p = 2143 then (2/309103) else if p = 9343 then (2/309103) else 0) (2/309103) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node11 : Forest 39 487 0 8796093022208 {47,67,73,103,127,487} := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node12 : Forest 39 751 0 17592186044416 {61,67,73,103,127,751} := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node13 : Forest 39 823 0 8796093022208 {47,61,67,73,127,823} := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node14 : Forest 39 1951 0 35184372088832 {47,67,73,103,127,1951} := by
  apply verified (z := 13184) (H := 89024) (e := 17) divs
    (fun p => if p = 47 then (113886449/1887331221270) else if p = 67 then (1/17151) else if p = 73 then (70483/825243210) else if p = 103 then (62863/1164420840) else if p = 127 then (2/89023) else if p = 1951 then (1/7803) else 0) (2/89023) [(2143,0,1125899906842624,{47,73,103,127,1951,2143}),(8191,0,288230376151711744,{47,67,73,103,127,1951,8191}),(9343,0,4503599627370496,{47,67,103,127,1951,9343}),(9781,0,70368744177664,{47,103,127,1951,9781}),(13183,0,4503599627370496,{47,67,73,127,1951,13183})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact node15
    · exact node16
    · exact node210
    · exact node212
    · exact node213

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node214 : Forest 39 2143 0 35184372088832 {47,61,73,103,127,2143} := by
  apply verified (z := 9344) (H := 80776) (e := 17) divs
    (fun p => if p = 47 then (9311693/132853388850) else if p = 61 then (21761/208561050) else if p = 73 then (461/5546550) else if p = 103 then (1/6591) else if p = 127 then (2/80775) else if p = 2143 then (2/80775) else 0) (2/80775) [(8191,0,288230376151711744,{47,61,73,103,127,2143,8191}),(9343,0,4503599627370496,{47,61,103,127,2143,9343})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node215
    · exact node236

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node245 : Forest 39 487 0 35184372088832 {47,73,103,127,271,487} := by
  apply verified (z := 488) (H := 12010) (e := 13) divs
    (fun p => if p = 47 then (1/375) else if p = 73 then (1/4671) else if p = 103 then (1/411) else if p = 127 then (2/12009) else if p = 271 then (1/270) else if p = 487 then (2/12009) else 0) (2/12009) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node10 : Forest 40 127 0 1099511627776 {47,61,67,73,103,127} := by
  apply verified (z := 2144) (H := 124820) (e := 13) divs
    (fun p => if p = 47 then (113358761/1847646478314) else if p = 61 then (109327/966847974) else if p = 67 then (1/17151) else if p = 73 then (1/4671) else if p = 103 then (1/6591) else if p = 127 then (2/124819) else 0) (2/124819) [(487,0,8796093022208,{47,67,73,103,127,487}),(751,0,17592186044416,{61,67,73,103,127,751}),(823,0,8796093022208,{47,61,67,73,127,823}),(1951,0,35184372088832,{47,67,73,103,127,1951}),(2143,0,35184372088832,{47,61,73,103,127,2143})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact node11
    · exact node12
    · exact node13
    · exact node14
    · exact node214

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node237 : Forest 40 487 0 68719476736 {47,67,73,103,487} := by
  apply verified (z := 488) (H := 15600) (e := 13) divs
    (fun p => if p = 47 then (1/375) else if p = 67 then (1/1071) else if p = 73 then (1/4671) else if p = 103 then (1/411) else if p = 487 then (1/7791) else 0) (2/15599) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node244 : Forest 40 271 0 4398046511104 {47,61,73,103,127,271} := by
  apply verified (z := 488) (H := 3328) (e := 13) divs
    (fun p => if p = 47 then (1/375) else if p = 61 then (1/975) else if p = 73 then (2/3327) else if p = 103 then (1/411) else if p = 127 then (2/3327) else if p = 271 then (1/270) else 0) (2/3327) [(487,0,35184372088832,{47,73,103,127,271,487})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node245

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node9 : Forest 41 103 0 8589934592 {47,61,67,73,103} := by
  apply verified (z := 488) (H := 3993) (e := 13) divs
    (fun p => if p = 47 then (1/375) else if p = 61 then (1/975) else if p = 67 then (1/1071) else if p = 73 then (1/1996) else if p = 103 then (1/411) else 0) (1/1996) [(127,0,1099511627776,{47,61,67,73,103,127}),(487,0,68719476736,{47,67,73,103,487})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node10
    · exact node237

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node238 : Forest 41 127 0 137438953472 {13,47,61,67,73,127} := by
  apply verified (z := 128) (H := 3786) (e := 13) divs
    (fun p => if p = 13 then (1/831) else if p = 47 then (1/375) else if p = 61 then (1/243) else if p = 67 then (1/1071) else if p = 73 then (2/3785) else if p = 127 then (2/3785) else 0) (2/3785) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node240 : Forest 41 127 0 549755813888 {37,47,61,67,103,127} := by
  apply verified (z := 128) (H := 2766) (e := 13) divs
    (fun p => if p = 37 then (2/2765) else if p = 47 then (1/375) else if p = 61 then (1/243) else if p = 67 then (1/1071) else if p = 103 then (1/411) else if p = 127 then (2/2765) else 0) (2/2765) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node243 : Forest 41 127 0 274877906944 {17,47,61,73,103,127} := by
  apply verified (z := 272) (H := 2556) (e := 13) divs
    (fun p => if p = 17 then (1/543) else if p = 47 then (1/375) else if p = 61 then (1/243) else if p = 73 then (2/2555) else if p = 103 then (1/411) else if p = 127 then (2/2555) else 0) (2/2555) [(271,0,4398046511104,{47,61,73,103,127,271})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node244

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node252 : Forest 41 127 0 549755813888 {31,47,67,73,103,127} := by
  apply verified (z := 128) (H := 2343) (e := 13) divs
    (fun p => if p = 31 then (1/495) else if p = 47 then (1/375) else if p = 67 then (1/1071) else if p = 73 then (1/1171) else if p = 103 then (1/411) else if p = 127 then (1/1171) else 0) (1/1171) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node259 : Forest 41 127 1 68719476736 {61,67,73,103,127} := by
  apply verified (z := 128) (H := 1837) (e := 13) divs
    (fun p => if p = 61 then (1/243) else if p = 67 then (1/918) else if p = 73 then (1/918) else if p = 103 then (1/411) else if p = 127 then (1/918) else 0) (1/95) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node8 : Forest 42 73 0 1073741824 {13,47,61,67,73} := by
  apply verified (z := 128) (H := 1913) (e := 13) divs
    (fun p => if p = 13 then (1/831) else if p = 47 then (1/375) else if p = 61 then (1/243) else if p = 67 then (1/956) else if p = 73 then (1/956) else 0) (1/956) [(103,0,8589934592,{47,61,67,73,103}),(127,0,137438953472,{13,47,61,67,73,127})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node9
    · exact node238

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node239 : Forest 42 103 0 4294967296 {37,47,61,67,103} := by
  apply verified (z := 128) (H := 1580) (e := 13) divs
    (fun p => if p = 37 then (2/1579) else if p = 47 then (1/375) else if p = 61 then (1/243) else if p = 67 then (2/1579) else if p = 103 then (1/411) else 0) (2/1579) [(127,0,549755813888,{37,47,61,67,103,127})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node240

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node242 : Forest 42 103 0 2147483648 {17,47,61,73,103} := by
  apply verified (z := 128) (H := 1500) (e := 13) divs
    (fun p => if p = 17 then (1/135) else if p = 47 then (1/375) else if p = 61 then (1/243) else if p = 73 then (2/1499) else if p = 103 then (1/411) else 0) (2/1499) [(127,0,274877906944,{17,47,61,73,103,127})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node243

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node246 : Forest 42 127 0 34359738368 {13,17,47,61,73,127} := by
  apply verified (z := 128) (H := 1593) (e := 13) divs
    (fun p => if p = 13 then (1/796) else if p = 17 then (1/135) else if p = 47 then (1/375) else if p = 61 then (1/243) else if p = 73 then (1/796) else if p = 127 then (1/796) else 0) (1/796) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node248 : Forest 42 127 0 137438953472 {17,37,47,61,103,127} := by
  apply verified (z := 128) (H := 1382) (e := 13) divs
    (fun p => if p = 17 then (1/135) else if p = 37 then (2/1381) else if p = 47 then (1/375) else if p = 61 then (1/243) else if p = 103 then (1/411) else if p = 127 then (2/1381) else 0) (2/1381) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node251 : Forest 42 103 0 4294967296 {31,47,67,73,103} := by
  apply verified (z := 128) (H := 1414) (e := 13) divs
    (fun p => if p = 31 then (1/495) else if p = 47 then (1/375) else if p = 67 then (2/1413) else if p = 73 then (2/1413) else if p = 103 then (1/411) else 0) (2/1413) [(127,0,549755813888,{31,47,67,73,103,127})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node252

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node258 : Forest 42 103 1 536870912 {61,67,73,103} := by
  apply verified (z := 128) (H := 1190) (e := 13) divs
    (fun p => if p = 61 then (1/243) else if p = 67 then (2/1189) else if p = 73 then (2/1189) else if p = 103 then (1/411) else 0) (1/95) [(127,1,68719476736,{61,67,73,103,127})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node259

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node263 : Forest 42 103 0 268435456 {61,73,101,103} := by
  apply verified (z := 104) (H := 877) (e := 7) divs
    (fun p => if p = 61 then (1/243) else if p = 73 then (1/438) else if p = 101 then (1/438) else if p = 103 then (1/411) else 0) (1/438) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node265 : Forest 42 127 1 17179869184 {17,61,73,103,127} := by
  apply verified (z := 128) (H := 1107) (e := 13) divs
    (fun p => if p = 17 then (1/135) else if p = 61 then (1/243) else if p = 73 then (1/553) else if p = 103 then (1/411) else if p = 127 then (1/553) else 0) (1/95) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node7 : Forest 43 67 0 536870912 {13,37,47,61,67} := by
  apply verified (z := 104) (H := 3327) (e := 7) divs
    (fun p => if p = 13 then (1/831) else if p = 37 then (1/1663) else if p = 47 then (1/375) else if p = 61 then (1/243) else if p = 67 then (1/1071) else 0) (1/1663) [(73,0,1073741824,{13,47,61,67,73}),(103,0,4294967296,{37,47,61,67,103})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node8
    · exact node239

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node241 : Forest 43 73 0 268435456 {13,17,47,61,73} := by
  apply verified (z := 128) (H := 1070) (e := 13) divs
    (fun p => if p = 13 then (2/1069) else if p = 17 then (1/135) else if p = 47 then (1/375) else if p = 61 then (1/243) else if p = 73 then (2/1069) else 0) (2/1069) [(103,0,2147483648,{17,47,61,73,103}),(127,0,34359738368,{13,17,47,61,73,127})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node242
    · exact node246

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node247 : Forest 43 103 0 1073741824 {17,37,47,61,103} := by
  apply verified (z := 128) (H := 958) (e := 13) divs
    (fun p => if p = 17 then (1/135) else if p = 37 then (2/957) else if p = 47 then (1/375) else if p = 61 then (1/243) else if p = 103 then (1/411) else 0) (2/957) [(127,0,137438953472,{17,37,47,61,103,127})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node248

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node250 : Forest 43 73 0 536870912 {13,31,47,67,73} := by
  apply verified (z := 104) (H := 1026) (e := 7) divs
    (fun p => if p = 13 then (2/1025) else if p = 31 then (1/495) else if p = 47 then (1/375) else if p = 67 then (2/1025) else if p = 73 then (2/1025) else 0) (2/1025) [(103,0,4294967296,{31,47,67,73,103})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node251

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node254 : Forest 43 103 0 1073741824 {17,31,47,73,103} := by
  apply verified (z := 104) (H := 896) (e := 7) divs
    (fun p => if p = 17 then (1/135) else if p = 31 then (2/895) else if p = 47 then (1/375) else if p = 73 then (2/895) else if p = 103 then (1/411) else 0) (2/895) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node257 : Forest 43 73 1 67108864 {13,61,67,73} := by
  apply verified (z := 104) (H := 2710) (e := 7) divs
    (fun p => if p = 13 then (1/831) else if p = 61 then (1/243) else if p = 67 then (1/1071) else if p = 73 then (2/2709) else 0) (1/95) [(103,1,536870912,{61,67,73,103})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node258

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node260 : Forest 43 103 1 268435456 {37,61,67,103} := by
  apply verified (z := 104) (H := 2469) (e := 7) divs
    (fun p => if p = 37 then (1/1234) else if p = 61 then (1/243) else if p = 67 then (1/1071) else if p = 103 then (1/411) else 0) (1/95) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node262 : Forest 43 101 0 33554432 {13,61,73,101} := by
  apply verified (z := 104) (H := 690) (e := 7) divs
    (fun p => if p = 13 then (2/689) else if p = 61 then (1/243) else if p = 73 then (2/689) else if p = 101 then (2/689) else 0) (2/689) [(103,0,268435456,{61,73,101,103})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node263

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node264 : Forest 43 103 1 134217728 {17,61,73,103} := by
  apply verified (z := 128) (H := 802) (e := 13) divs
    (fun p => if p = 17 then (1/135) else if p = 61 then (1/243) else if p = 73 then (2/801) else if p = 103 then (2/801) else 0) (1/95) [(127,1,17179869184,{17,61,73,103,127})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node265

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node268 : Forest 43 103 1 268435456 {31,67,73,103} := by
  apply verified (z := 104) (H := 777) (e := 7) divs
    (fun p => if p = 31 then (1/388) else if p = 67 then (1/388) else if p = 73 then (1/388) else if p = 103 then (1/388) else 0) (1/95) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node273 : Forest 43 103 0 2147483648 {19,47,61,67,103} := by
  apply verified (z := 104) (H := 731) (e := 7) divs
    (fun p => if p = 19 then (1/75) else if p = 47 then (1/365) else if p = 61 then (1/243) else if p = 67 then (1/365) else if p = 103 then (1/365) else 0) (1/365) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node6 : Forest 44 61 0 134217728 {13,17,37,47,61} := by
  apply verified (z := 104) (H := 765) (e := 7) divs
    (fun p => if p = 13 then (1/382) else if p = 17 then (1/135) else if p = 37 then (1/382) else if p = 47 then (1/375) else if p = 61 then (1/243) else 0) (1/382) [(67,0,536870912,{13,37,47,61,67}),(73,0,268435456,{13,17,47,61,73}),(103,0,1073741824,{17,37,47,61,103})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact node7
    · exact node241
    · exact node247

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node249 : Forest 44 67 0 268435456 {13,31,37,47,67} := by
  apply verified (z := 74) (H := 5935) (e := 7) divs
    (fun p => if p = 13 then (1/51) else if p = 31 then (1/495) else if p = 37 then (1/2967) else if p = 47 then (1/375) else if p = 67 then (1/1071) else 0) (1/2967) [(73,0,536870912,{13,31,47,67,73})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node250

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node253 : Forest 44 73 0 134217728 {13,17,31,47,73} := by
  apply verified (z := 104) (H := 725) (e := 7) divs
    (fun p => if p = 13 then (1/362) else if p = 17 then (1/135) else if p = 31 then (1/362) else if p = 47 then (1/362) else if p = 73 then (1/362) else 0) (1/362) [(103,0,1073741824,{17,31,47,73,103})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node254

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node256 : Forest 44 67 1 33554432 {13,37,61,67} := by
  apply verified (z := 104) (H := 677) (e := 7) divs
    (fun p => if p = 13 then (1/338) else if p = 37 then (1/338) else if p = 61 then (1/243) else if p = 67 then (1/338) else 0) (1/95) [(73,1,67108864,{13,61,67,73}),(103,1,268435456,{37,61,67,103})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node257
    · exact node260

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node261 : Forest 44 73 1 16777216 {13,17,61,73} := by
  apply verified (z := 104) (H := 662) (e := 7) divs
    (fun p => if p = 13 then (2/661) else if p = 17 then (1/135) else if p = 61 then (1/243) else if p = 73 then (2/661) else 0) (1/95) [(101,0,33554432,{13,61,73,101}),(103,1,134217728,{17,61,73,103})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node262
    · exact node264

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node267 : Forest 44 73 1 33554432 {13,31,67,73} := by
  apply verified (z := 104) (H := 646) (e := 7) divs
    (fun p => if p = 13 then (2/645) else if p = 31 then (2/645) else if p = 67 then (2/645) else if p = 73 then (2/645) else 0) (1/95) [(103,1,268435456,{31,67,73,103})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node268

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node272 : Forest 44 67 0 268435456 {13,19,47,61,67} := by
  apply verified (z := 104) (H := 614) (e := 7) divs
    (fun p => if p = 13 then (2/613) else if p = 19 then (1/75) else if p = 47 then (2/613) else if p = 61 then (1/243) else if p = 67 then (2/613) else 0) (2/613) [(103,0,2147483648,{19,47,61,67,103})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node273

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node289 : Forest 44 71 0 536870912 {13,37,47,61,71} := by
  apply verified (z := 72) (H := 407) (e := 7) divs
    (fun p => if p = 13 then (1/51) else if p = 37 then (1/36) else if p = 47 then (1/203) else if p = 61 then (1/203) else if p = 71 then (1/141) else 0) (1/203) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node5 : Forest 45 47 0 67108864 {13,17,31,37,47} := by
  apply verified (z := 74) (H := 572) (e := 7) divs
    (fun p => if p = 13 then (1/51) else if p = 17 then (1/135) else if p = 31 then (2/571) else if p = 37 then (2/571) else if p = 47 then (2/571) else 0) (2/571) [(61,0,134217728,{13,17,37,47,61}),(67,0,268435456,{13,31,37,47,67}),(73,0,134217728,{13,17,31,47,73})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact node6
    · exact node249
    · exact node253

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node255 : Forest 45 61 1 8388608 {13,17,37,61} := by
  apply verified (z := 74) (H := 4263) (e := 7) divs
    (fun p => if p = 13 then (1/51) else if p = 17 then (1/135) else if p = 37 then (1/2131) else if p = 61 then (1/243) else 0) (17/1350) [(67,1,33554432,{13,37,61,67}),(73,1,16777216,{13,17,61,73})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node256
    · exact node261

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node266 : Forest 45 67 1 16777216 {13,31,37,67} := by
  apply verified (z := 74) (H := 523) (e := 7) divs
    (fun p => if p = 13 then (1/51) else if p = 31 then (1/261) else if p = 37 then (1/261) else if p = 67 then (1/261) else 0) (1/95) [(73,1,33554432,{13,31,67,73})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node267

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node269 : Forest 45 73 1 8388608 {13,17,31,73} := by
  apply verified (z := 74) (H := 1541) (e := 7) divs
    (fun p => if p = 13 then (1/51) else if p = 17 then (1/135) else if p = 31 then (1/495) else if p = 73 then (1/770) else 0) (17/1350) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node271 : Forest 45 61 0 67108864 {13,17,19,47,61} := by
  apply verified (z := 68) (H := 494) (e := 7) divs
    (fun p => if p = 13 then (1/51) else if p = 17 then (1/135) else if p = 19 then (1/75) else if p = 47 then (2/493) else if p = 61 then (1/243) else 0) (2/493) [(67,0,268435456,{13,19,47,61,67})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node272

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node274 : Forest 45 67 0 134217728 {13,19,31,47,67} := by
  apply verified (z := 68) (H := 485) (e := 7) divs
    (fun p => if p = 13 then (1/51) else if p = 19 then (1/75) else if p = 31 then (1/242) else if p = 47 then (1/242) else if p = 67 then (1/242) else 0) (1/242) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node276 : Forest 45 67 1 16777216 {13,19,61,67} := by
  apply verified (z := 68) (H := 457) (e := 7) divs
    (fun p => if p = 13 then (1/51) else if p = 19 then (1/75) else if p = 61 then (1/228) else if p = 67 then (1/228) else 0) (1/95) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node279 : Forest 45 67 0 8388608 {13,37,47,67} := by
  apply verified (z := 68) (H := 1170) (e := 7) divs
    (fun p => if p = 13 then (1/51) else if p = 37 then (1/36) else if p = 47 then (1/375) else if p = 67 then (2/1169) else 0) (2/1169) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node288 : Forest 45 61 2 67108864 {13,37,47,61} := by
  apply verified (z := 72) (H := 1215) (e := 7) divs
    (fun p => if p = 13 then (1/51) else if p = 37 then (1/36) else if p = 47 then (1/375) else if p = 61 then (1/243) else 0) (1/95) [(71,0,536870912,{13,37,47,61,71})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node289

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node4 : Forest 46 37 1 4194304 {13,17,31,37} := by
  apply verified (z := 74) (H := 434) (e := 7) divs
    (fun p => if p = 13 then (1/51) else if p = 17 then (1/135) else if p = 31 then (2/433) else if p = 37 then (2/433) else 0) (17/1350) [(47,0,67108864,{13,17,31,37,47}),(61,1,8388608,{13,17,37,61}),(67,1,16777216,{13,31,37,67}),(73,1,8388608,{13,17,31,73})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact node5
    · exact node255
    · exact node266
    · exact node269

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node270 : Forest 46 47 0 33554432 {13,17,19,31,47} := by
  apply verified (z := 68) (H := 408) (e := 7) divs
    (fun p => if p = 13 then (1/51) else if p = 17 then (1/135) else if p = 19 then (1/75) else if p = 31 then (2/407) else if p = 47 then (2/407) else 0) (2/407) [(61,0,67108864,{13,17,19,47,61}),(67,0,134217728,{13,19,31,47,67})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node271
    · exact node274

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node275 : Forest 46 61 1 4194304 {13,17,19,61} := by
  apply verified (z := 68) (H := 388) (e := 7) divs
    (fun p => if p = 13 then (1/51) else if p = 17 then (1/135) else if p = 19 then (1/75) else if p = 61 then (2/387) else 0) (17/1350) [(67,1,16777216,{13,19,61,67})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node276

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node278 : Forest 46 47 0 2097152 {13,17,37,47} := by
  apply verified (z := 68) (H := 332) (e := 7) divs
    (fun p => if p = 13 then (1/51) else if p = 17 then (1/135) else if p = 37 then (1/36) else if p = 47 then (2/331) else 0) (2/331) [(67,0,8388608,{13,37,47,67})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node279

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node283 : Forest 46 61 0 16777216 {5,13,17,47,61} := by
  apply verified (z := 62) (H := 299) (e := 7) divs
    (fun p => if p = 5 then (1/39) else if p = 13 then (1/51) else if p = 17 then (1/33) else if p = 47 then (1/149) else if p = 61 then (1/149) else 0) (1/149) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node287 : Forest 46 47 2 33554432 {13,31,37,47} := by
  apply verified (z := 62) (H := 353) (e := 7) divs
    (fun p => if p = 13 then (1/51) else if p = 31 then (1/176) else if p = 37 then (1/36) else if p = 47 then (1/176) else 0) (1/70) [(61,2,67108864,{13,37,47,61})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node288

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node290 : Forest 46 53 0 4194304 {13,31,37,53} := by
  apply verified (z := 54) (H := 260) (e := 7) divs
    (fun p => if p = 13 then (1/51) else if p = 31 then (1/30) else if p = 37 then (1/36) else if p = 53 then (1/105) else 0) (2/259) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node291 : Forest 46 61 3 4194304 {13,37,61} := by
  apply verified (z := 62) (H := 341) (e := 7) divs
    (fun p => if p = 13 then (1/51) else if p = 37 then (1/36) else if p = 61 then (1/170) else 0) (1/70) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node3 : Forest 47 31 1 2097152 {13,17,19,31} := by
  apply verified (z := 62) (H := 334) (e := 7) divs
    (fun p => if p = 13 then (1/51) else if p = 17 then (1/33) else if p = 19 then (1/75) else if p = 31 then (2/333) else 0) (1/95) [(37,1,4194304,{13,17,31,37}),(47,0,33554432,{13,17,19,31,47}),(61,1,4194304,{13,17,19,61})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact node4
    · exact node270
    · exact node275

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node277 : Forest 47 37 1 131072 {13,17,37} := by
  apply verified (z := 48) (H := 275) (e := 7) divs
    (fun p => if p = 13 then (1/51) else if p = 17 then (1/33) else if p = 37 then (1/36) else 0) (1/95) [(47,0,2097152,{13,17,37,47})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node278

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node282 : Forest 47 47 0 8388608 {5,13,17,31,47} := by
  apply verified (z := 62) (H := 266) (e := 7) divs
    (fun p => if p = 5 then (1/39) else if p = 13 then (1/51) else if p = 17 then (1/33) else if p = 31 then (2/265) else if p = 47 then (2/265) else 0) (2/265) [(61,0,16777216,{5,13,17,47,61})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node283

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node286 : Forest 47 37 3 2097152 {13,31,37} := by
  apply verified (z := 62) (H := 304) (e := 7) divs
    (fun p => if p = 13 then (1/51) else if p = 31 then (2/303) else if p = 37 then (1/36) else 0) (1/70) [(47,2,33554432,{13,31,37,47}),(53,0,4194304,{13,31,37,53}),(61,3,4194304,{13,37,61})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact node287
    · exact node290
    · exact node291

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node292 : Forest 47 47 2 16777216 {13,19,31,47} := by
  apply verified (z := 48) (H := 293) (e := 7) divs
    (fun p => if p = 13 then (1/51) else if p = 19 then (1/75) else if p = 31 then (1/30) else if p = 47 then (1/146) else 0) (1/70) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node294 : Forest 47 47 2 1048576 {13,37,47} := by
  apply verified (z := 48) (H := 249) (e := 7) divs
    (fun p => if p = 13 then (1/51) else if p = 37 then (1/36) else if p = 47 then (1/124) else 0) (1/70) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node2 : Forest 48 19 1 65536 {13,17,19} := by
  apply verified (z := 38) (H := 226) (e := 7) divs
    (fun p => if p = 13 then (1/51) else if p = 17 then (1/33) else if p = 19 then (1/75) else 0) (1/23) [(31,1,2097152,{13,17,19,31}),(37,1,131072,{13,17,37})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node3
    · exact node277

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node280 : Forest 48 29 0 32768 {13,17,29} := by
  apply verified (z := 30) (H := 508) (e := 5) divs
    (fun p => if p = 13 then (1/51) else if p = 17 then (1/33) else if p = 29 then (1/231) else 0) (2/507) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node281 : Forest 48 31 1 524288 {5,13,17,31} := by
  apply verified (z := 48) (H := 234) (e := 7) divs
    (fun p => if p = 5 then (1/39) else if p = 13 then (1/51) else if p = 17 then (1/33) else if p = 31 then (1/30) else 0) (1/95) [(47,0,8388608,{5,13,17,31,47})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node282

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node285 : Forest 48 31 3 1048576 {13,19,31} := by
  apply verified (z := 48) (H := 259) (e := 7) divs
    (fun p => if p = 13 then (1/51) else if p = 19 then (1/75) else if p = 31 then (1/30) else 0) (1/70) [(37,3,2097152,{13,31,37}),(47,2,16777216,{13,19,31,47})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact node286
    · exact node292

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node293 : Forest 48 37 3 65536 {13,37} := by
  apply verified (z := 48) (H := 221) (e := 7) divs
    (fun p => if p = 13 then (1/51) else if p = 37 then (1/36) else 0) (1/70) [(47,2,1048576,{13,37,47})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node294

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node295 : Forest 48 47 2 524288 {13,19,47} := by
  apply verified (z := 48) (H := 214) (e := 7) divs
    (fun p => if p = 13 then (1/51) else if p = 19 then (1/75) else if p = 47 then (2/213) else 0) (1/70) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node297 : Forest 48 31 2 524288 {13,29,31} := by
  apply verified (z := 32) (H := 621) (e := 7) divs
    (fun p => if p = 13 then (1/51) else if p = 29 then (1/231) else if p = 31 then (1/30) else 0) (1/23) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node299 : Forest 48 47 2 4194304 {5,13,31,47} := by
  apply verified (z := 48) (H := 223) (e := 7) divs
    (fun p => if p = 5 then (1/39) else if p = 13 then (1/51) else if p = 31 then (1/30) else if p = 47 then (1/111) else 0) (1/70) []
  · decide +kernel
  · simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node1 : Forest 49 17 1 16384 {5,13,17} := by
  apply verified (z := 32) (H := 171) (e := 7) divs
    (fun p => if p = 5 then (1/39) else if p = 13 then (1/51) else if p = 17 then (1/33) else 0) (1/23) [(19,1,65536,{13,17,19}),(29,0,32768,{13,17,29}),(31,1,524288,{5,13,17,31})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact node2
    · exact node280
    · exact node281

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node284 : Forest 49 19 3 32768 {13,19} := by
  apply verified (z := 48) (H := 194) (e := 7) divs
    (fun p => if p = 13 then (1/51) else if p = 19 then (1/75) else 0) (1/70) [(31,3,1048576,{13,19,31}),(37,3,65536,{13,37}),(47,2,524288,{13,19,47})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact node285
    · exact node293
    · exact node295

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node296 : Forest 49 29 2 16384 {13,29} := by
  apply verified (z := 32) (H := 154) (e := 7) divs
    (fun p => if p = 13 then (1/51) else if p = 29 then (2/153) else 0) (1/23) [(31,2,524288,{13,29,31})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node297

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node298 : Forest 49 31 3 262144 {5,13,31} := by
  apply verified (z := 48) (H := 204) (e := 7) divs
    (fun p => if p = 5 then (1/39) else if p = 13 then (1/51) else if p = 31 then (1/30) else 0) (1/70) [(47,2,4194304,{5,13,31,47})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact node299

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem node0 : Forest 50 13 3 8192 {5,13} := by
  apply verified (z := 32) (H := 158) (e := 7) divs
    (fun p => if p = 5 then (1/39) else if p = 13 then (1/51) else 0) (1/23) [(17,1,16384,{5,13,17}),(19,3,32768,{13,19}),(29,2,16384,{13,29}),(31,3,262144,{5,13,31})]
  · decide +kernel
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact node1
    · exact node284
    · exact node296
    · exact node298

theorem evaluated : Forest 50 13 3 8192 {5,13} := node0
end SevenCutoff

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1.H2 := by
  refine ⟨SevenCutoff.Forest, SevenCutoff.evaluated, ?_, ?_⟩
  · intro b c D X h
    exact h
  · intro l b c D X h
    exact h
