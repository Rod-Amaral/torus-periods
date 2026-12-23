import TorusFiveSpinRank
namespace Torus.Mirror.Spin
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}

variable {D:Curve p}

def exceptions (D:Curve p) := univ.filter (fun y:F=>delta D y=0)
def pool (D:Curve p) (T:Finset F) (y:F) :=
  T.filter (fun v=>delta D y≠0 ∧ v≠y ∧ flip D v y∈T)

theorem pool_mass (nz:∀t∈T,delta D t≠0) (few:(exceptions D).card≤2) :
    T.card*(T.card-3)≤∑y:F,(pool D T y).card := by
  let L (v:F):=univ.filter (fun y=>delta D y≠0 ∧ v≠y ∧ flip D v y∈T)
  have pay (v:F) (hv:v∈T) : T.card-3≤(L v).card:=by
    let B:=T.erase v
    have incl:B.image (flip D v)⊆L v∪exceptions D:=by
      intro y h
      obtain ⟨x,hx,rfl⟩:=mem_image.mp h
      obtain ⟨ne,s⟩:=mem_erase.mp hx
      by_cases e:delta D (flip D v x)=0
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,e⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e,Ne.symm (flip_ne (nz v hv) ne),
        by rwa [flip_twice (nz v hv)]⟩)
    have t:=(card_le_card incl).trans (card_union_le _ _)
    rw [card_image_of_injective _ (flip_inj (nz v hv)),show B=T.erase v from rfl,card_erase_of_mem hv] at t
    omega
  have z:=sum_le_sum pay
  rw [sum_const,smul_eq_mul] at z
  apply z.trans_eq
  unfold L pool
  simp_rw [card_filter]
  rw [sum_comm]

theorem pool_exists (nz:∀t∈T,delta D t≠0) (few:(exceptions D).card≤2) (many:p≤2*d*T.card)
    (big:100*d^2≤p) :
    ∃y:F,delta D y≠0 ∧ 4≤(pool D T y).card ∧ 2*p<32*d^2*(pool D T y).card := by
  obtain ⟨y,_,maxi⟩:=exists_max_image univ (fun y=> (pool D T y).card) univ_nonempty
  have c:=sum_le_sum maxi
  rw [sum_const,card_univ,ZMod.card,smul_eq_mul] at c
  have v:=(pool_mass nz few).trans c
  have hp:=(Tree.prime p).pos
  have t:6≤T.card:=by
    by_contra! h
    have d0:0<d:=by
      by_contra! no
      have z:d=0:=by omega
      rw [z] at many;omega
    nlinarith
  have w:2*p<32*d^2*(pool D T y).card:=by
    have l:T.card^2≤2*(p*(pool D T y).card):=by
      nlinarith [Nat.mul_le_mul_left T.card (show T.card≤2*(T.card-3) by omega)]
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le p)
    nlinarith only [Nat.pow_le_pow_left many 2,Nat.mul_le_mul_left (d^2) l,
      show 0<p^2 by positivity]
  have r:4≤(pool D T y).card:=by
    by_contra! e
    nlinarith [Nat.mul_le_mul_left (d^2) (show (pool D T y).card≤3 by omega)]
  obtain ⟨z,hz⟩:=card_pos.mp (by omega:0<(pool D T y).card)
  exact ⟨y,(mem_filter.mp hz).2.1,r,w⟩

#print axioms pool_exists
end
end Torus.Mirror.Spin
