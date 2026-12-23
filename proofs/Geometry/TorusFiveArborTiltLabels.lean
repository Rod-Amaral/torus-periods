import TorusFiveArborTiltSafeCurve
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Rigid
open Transversal Strips Paired
variable [Fact p.Prime] {W:Finset ι} {u:ℤ→ℤ} {i j l:ι}
local notation "F" => ZMod p

variable {z:ZMod p}

def Pattern (m p:ℕ) (f:ι→Point) (V:Finset ι):Prop:=
  ∀t c:ℤ,let W:=pick m (fun y=>t*y+c) f V
         W.card=p*2 ∧ safe p (p^2) f W

theorem Pattern.curves (odd:2<p) (T:Pattern m p f V) (z:F):
    Curves m f (piece f V z) (first p f) (top p f):=by
  intro t c
  dsimp only
  rw [piece_pick]
  exact (T t c).2.curve odd (T t c).1

theorem Pattern.frame (hm:0<m) (odd:2<p) (T:Pattern m p f V) (U:Local m u)
    (N:(piece f (pick m u f V) z).Nonempty):
    Frame (first p f) (piece f (pick m u f V) z):=by
  rw [←piece_pick] at N ⊢
  exact (T.curves odd z).frames.every hm U N

theorem Pattern.labels (hm:0<m) (odd:2<p) (T:Pattern m p f V) (U:Local m u):
    ((pick m u f V).image (bottom p f)).card=2:=by
  let W:=pick m u f V
  have E:W.card=p*2:=AffineTest.every hm (k:=p*2) (fun t c=>(T t c).1) U
  have K:W.card=∑z∈W.image (bottom p f),(piece f W z).card:=
    card_eq_sum_card_fiberwise (f:=bottom p f) (fun i hi=>mem_image_of_mem _ hi)
  have L (z:F) (hz:z∈W.image (bottom p f)):(piece f W z).card=p:=by
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hz
    have H:(piece f W (bottom p f i)).Nonempty:=⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
    exact (T.frame hm odd U H).2.trans (ZMod.card _)
  rw [E,sum_congr rfl L,sum_const,smul_eq_mul,mul_comm p 2] at K
  exact Nat.eq_of_mul_eq_mul_right (by omega:p>0) K.symm

theorem Pattern.matches (hm:0<m) (big:5≤p) (co:m.Coprime p)
    (T:Pattern m p f V) (U:Local m u)
    (N:(piece f (pick m u f V) z).Nonempty):
    ∃x:ℤ,∀i∈piece f (pick m u f V) z,∃j∈pick m (fun _=>x) f V,
      (f i).1 ≡ (f j).1 [ZMOD p] ∧ (f i).2 ≡ (f j).2 [ZMOD ↑(p^2:ℕ)]:=by
  have odd:2<p:=by omega
  have J:=T.frame hm odd U N
  rw [←piece_pick] at N
  obtain ⟨x,A,E⟩:=(T.curves odd z).column hm big co U N
  rw [piece_pick] at A
  rw [piece_pick,piece_pick] at E
  have G:=T.frame hm odd (constant m x) A
  refine ⟨x,?_⟩
  intro i hi
  obtain ⟨j,hj,H⟩:=G.onto (first p f i)
  have Y:top p f i=top p f j:=by
    rw [←J.value hi (top p f),E,←H,G.value hj]
  obtain ⟨K,L⟩:=mem_filter.mp hj
  refine ⟨j,K,(ZMod.intCast_eq_intCast_iff ..).mp H.symm,?_⟩
  have low:(f i).2%p=(f j).2%p:=(ZMod.intCast_eq_intCast_iff ..).mp
    (((mem_filter.mp hi).2).trans L.symm)
  have A:((f i).2/p:ℤ) ≡ ((f j).2/p:ℤ) [ZMOD p]:=(ZMod.intCast_eq_intCast_iff ..).mp Y
  rw [pow_two,Nat.cast_mul]
  have B:=Int.ModEq.mul_left' (c:=(p:ℤ)) A
  convert B.add_left ((f i).2%p) using 1
  · exact (Int.emod_add_mul_ediv _ _).symm
  rw [low,Int.emod_add_mul_ediv]

#print axioms Pattern.matches

end Rigid

end Torus.Projection
