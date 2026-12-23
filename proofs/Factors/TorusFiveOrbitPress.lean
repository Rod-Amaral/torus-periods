import TorusFiveOrbitRare
namespace Torus.Bridge
open Finset Torus.Strips
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p

variable {i j k:I} {u v:ZMod q} {L M : Option (ZMod p) × ZMod p}

theorem Board.rare_point (h:Board q p f) (hit:i∈ray f univ L) (at_u:low q (f i)=u) :
    (ray f univ L).card+(q+1)*(if L∈solo p f u then 1 else 0) ≤
      q+1+(if L∈rare p f u then (ray f (stripe f u) L).card else 0) := by
  by_cases yes : L∈solo p f u
  · rw [ite_eq_left yes,ite_eq_left (private_line yes),solo_point yes]
    omega
  rw [ite_eq_right yes]
  by_cases many : q+1<(ray f univ L).card
  · have g : L∈rare p f u := mem_filter.mpr ⟨mem_univ _,⟨i,mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,at_u⟩,(mem_filter.mp hit).2⟩⟩,.inr many⟩
    rw [ite_eq_left g,mul_zero,add_zero]
    exact (h.pick_large hit at_u many).2
  omega

theorem Board.one_cost (h:Board q p f) (thick:2≤(pile f u).card) (at_u:low q (f i)=u) :
    1≤∑ t:Option P, (if atLabel f i t∈solo p f u then 1 else 0 : ℕ) := by
  let c := col q (f i)
  have same := Nat.eq_of_mul_eq_mul_left (Tree.prime q).pos
    ((h.census c u).symm.trans (h.census 0 u))
  have a : i ∈ booth f c u := mem_booth.mpr ⟨rfl,at_u⟩
  obtain ⟨j,hj⟩ := card_pos.mp (show 0<((booth f c u).erase i).card by
    rw [card_erase_of_mem a,same];exact Nat.sub_pos_of_lt thick)
  obtain ⟨ne,b⟩ := mem_erase.mp hj
  obtain ⟨M,im,jm⟩ := meet (p:=p) (f:=f) (mem_univ i) (mem_univ j)
  rw [sum_boole,Nat.cast_id]
  exact card_pos.mpr ⟨M.1,mem_filter.mpr ⟨mem_univ _,by rw [at_eq im];exact h.chord a b ne.symm im jm⟩⟩

theorem Board.pressure (h:Board q p f) {c:ℕ} (hc:c≤1) (thick:2+c≤(pile f u).card)
    (at_u:low q (f i)=u) :
    q*copies p f i+(q+1)*c ≤ ∑ L∈rare p f u, contribution f u i L := by
  have cmp := sum_le_sum (s:=univ) (fun t _ => h.rare_point (hit_at (p:=p) f i t) at_u)
  simp only [sum_add_distrib,←mul_sum,mass_at,h.size,sum_const,card_univ,
    Fintype.card_option,ZMod.card,smul_eq_mul] at cmp
  have num : 1+c ≤ ∑ t:Option P, (if atLabel f i t∈solo p f u then 1 else 0 : ℕ) := by
    rcases (by omega : c=0 ∨ c=1) with rfl|rfl
    · exact h.one_cost thick at_u
    exact h.two_cost thick at_u
  have a := Nat.mul_le_mul_left (q+1) num
  have z := convert_sum f u i (rare p f u)
  have ge : 0<copies p f i := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  nlinarith only [cmp,a,z,show 1≤copies p f i from ge,h.lt]

#print axioms Board.pressure
end Torus.Bridge
