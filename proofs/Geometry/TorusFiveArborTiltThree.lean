import TorusFiveArborTiltClique
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Rigid
open Transversal Strips Paired
variable [Fact p.Prime] {W:Finset ι} {u:ℤ→ℤ} {i j l:ι}
local notation "F" => ZMod p

variable {X Y:ι→ZMod p} {v:ℤ→ℤ}

def Linked (m:ℕ) (f:ι→Point) (i j:ι):Prop:=
  ∀d:ℕ,d∣m → (f i).2 ≡ (f j).2 [ZMOD d] → (f i).1 ≡ (f j).1 [ZMOD d]

omit [Fact p.Prime] in
theorem Together.attach (U:Local m u) (B:W⊆pick m u f V)
    (H:∀j∈W,Linked m f i j):Together m f (insert i W):=by
  intro j hj l hl d D E
  rcases mem_insert.mp hj with rfl|a <;> rcases mem_insert.mp hl with rfl|b
  · exact .refl _
  · exact H _ b d D E
  · exact (H _ a d D E.symm).symm
  have K:=Int.natCast_dvd_natCast.mpr D
  exact (((mem_filter.mp (B a)).2.of_dvd K).trans (U _ D _ _ E)).trans
    ((mem_filter.mp (B b)).2.of_dvd K).symm

theorem quad_equal {g h:F→F} (G:g∈quadratics p) (L:h∈quadratics p)
    {A:Finset F} (K:2<A.card) (E:∀x∈A,g x=h x):g=h:=by
  obtain ⟨a,b,c,J⟩:=G
  obtain ⟨d,e,f,R⟩:=L
  have Z (x:F) (hx:x∈A):(a-d)*x^2+(b-e)*x+(c-f)=0:=by
    linear_combination E x hx - J x + R x
  obtain ⟨u,v',w'⟩:=Paired.eq_quad K Z
  funext x
  rw [J,R,sub_eq_zero.mp u,sub_eq_zero.mp v',sub_eq_zero.mp w']

theorem Curves.three (hm:0<m) (big:5≤p) (co:m.Coprime p)
    (C:Curves m f V X Y) (U:Local m u) (I:i∈V)
    (L:2<((pick m u f V).filter fun j=>Linked m f i j).card):
    Y i=recordAt X Y (pick m u f V) (X i):=by
  let W:=(pick m u f V).filter fun j=>Linked m f i j
  have A:W⊆pick m u f V:=filter_subset _ _
  have K:=Together.attach (i:=i) U A (fun j hj=>(mem_filter.mp hj).2)
  obtain ⟨v,R,E⟩:=K.realize hm
  have T:insert i W⊆pick m v f V:=by
    intro j hj
    have B:j∈V:=by
      rcases mem_insert.mp hj with rfl|b
      · exact I
      exact (mem_filter.mp (A b)).1
    have Y:j∈pick m v f (insert i W):=by rw [E];exact hj
    exact mem_filter.mpr ⟨B,(mem_filter.mp Y).2⟩
  have J:=T (mem_insert_self i W)
  have D:=C.every hm big co U ((card_pos.mp (lt_trans (by decide:0<2) L : 0<W.card)).mono A)
  have Q:=C.every hm big co R ⟨i,J⟩
  have Z:Set.InjOn X ↑W:=D.1.1.mono A
  have F₀:=quad_equal Q.inCode D.inCode
    (by rw [card_image_of_injOn Z];exact L : 2<(W.image X).card) (by
      intro x hx
      obtain ⟨j,hj,rfl⟩:=mem_image.mp hx
      exact (Q.1.value (T (mem_insert_of_mem hj)) Y).trans (D.1.value (A hj) Y).symm)
  rw [←F₀]
  exact (Q.1.value J Y).symm

#print axioms Curves.three

end Rigid

end Torus.Projection
