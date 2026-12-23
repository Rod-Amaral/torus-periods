import TorusFiveOrbitFlag
namespace Torus.Bridge
open Finset Torus.Strips
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p

variable {i j k:I} {u v:ZMod q} {L M : Option (ZMod p) × ZMod p}

omit [Fact q.Prime] in
theorem common_le (three:∀ i, copies p f i≤3) (u:Q) (ne:L≠M) :
    (ray f (stripe f u) L ∩ ray f (stripe f u) M).card ≤ 3 := by
  let V := ray f (stripe f u) L ∩ ray f (stripe f u) M
  rcases V.eq_empty_or_nonempty with e|⟨j,hj⟩
  · rw [show ray f (stripe f u) L ∩ ray f (stripe f u) M=∅ from e,card_empty];omega
  apply le_trans _ (three j)
  apply card_le_card
  intro i hi
  obtain ⟨il,im⟩ := mem_inter.mp hi
  obtain ⟨jl,jm⟩ := mem_inter.mp hj
  exact mem_filter.mpr ⟨mem_univ _,unique_hit ne (subray il) (subray im) (subray jl) (subray jm)⟩

omit [Fact q.Prime] in
theorem packed (three:∀ i, copies p f i≤3) (u:Q) (J:Finset (Option P × P)) :
    ∑ L∈J,(ray f (stripe f u) L).card ≤
    (J.biUnion (ray f (stripe f u))).card+3*J.card^2 := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert L J outside ih =>
    let g := ray (p:=p) f (stripe f u)
    have dis : (g L ∩ J.biUnion g).card≤J.card*3 := by
      have sub : g L ∩ J.biUnion g ⊆ J.biUnion fun M => g L ∩ g M := by
        intro i hi
        obtain ⟨il,r⟩ := mem_inter.mp hi
        obtain ⟨M,hm,im⟩ := mem_biUnion.mp r
        exact mem_biUnion.mpr ⟨M,hm,mem_inter.mpr ⟨il,im⟩⟩
      have small := (card_le_card sub).trans card_biUnion_le
      have d := sum_le_sum (s:=J) (fun M hm => common_le three u
        (show L≠M from fun e => outside (e.symm ▸ hm)))
      rw [sum_const,smul_eq_mul] at d
      exact small.trans d
    have e := card_union_add_card_inter (g L) (J.biUnion g)
    rw [sum_insert outside,biUnion_insert,card_insert_of_notMem outside]
    unfold g at dis e
    nlinarith only [dis,e,ih,Nat.zero_le J.card]

theorem Board.dense_few (h:Board q p f) (b:Test q p)
    (three:∀ i, copies p f i≤3) (u:Q) (d:ℕ) (large:40000≤q) (hd:d≤4) :
    (dense p f u d).card ≤ 4*d := by
  by_contra! no
  obtain ⟨J,sub,eq⟩ := exists_subset_card_eq (show 4*d+1≤(dense p f u d).card from no)
  have incl : J.biUnion (ray f (stripe f u)) ⊆ stripe f u := by
    intro i hi
    obtain ⟨M,_,im⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp im).1
  have cmp := sum_le_sum (s:=J) fun L hL =>
    (show q ≤ d*(ray f (stripe f u) L).card from (mem_filter.mp (sub hL)).2)
  rw [←mul_sum,sum_const,smul_eq_mul] at cmp
  have up := cmp.trans (Nat.mul_le_mul_left d ((packed three u J).trans
    (Nat.add_le_add_right ((card_le_card incl).trans (h.strip_bound b u)) _)))
  rw [eq] at up
  have k := Nat.mul_le_mul hd (Nat.pow_le_pow_left (show 4*d+1≤17 by omega) 2)
  nlinarith only [k,up,large]

#print axioms Board.dense_few
end Torus.Bridge
