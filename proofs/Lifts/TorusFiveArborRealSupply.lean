import TorusFiveArborRealAdd
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Genuine
variable {h e : ℕ} {u z l : ℤ}

open Box Box.Cycle Box.Cycle.Pattern

def FullCount (m k:ℕ) (f:ι→Point) (V:Finset ι) :=
  ∃(κ:Type) (g:κ→Point) (U:Finset κ), V.card+U.card=m*k ∧ Supplied m k f V g U

theorem FullCount.safe (A:FullCount m k f V) (hm:0<m) {u:ℤ→ℤ} (L:Local m u) :
    (pick m u f V).card≤k:=by
  obtain ⟨κ,g,U,_,T⟩:=A
  exact Nat.le.intro (T.every hm L)

theorem FullCount.layers (hm:0<m) (A:FullCount m k f V) (D:m.primeFactors.card≤2):
    Sheets m k f V:=by
  obtain ⟨κ,g,U,_,T⟩:=A
  obtain ⟨z,Z,E⟩:=colors (of_few hm D _ _ _ _ T.test)
  have L (i) (I:i∈V): Sum.inl i∈V.disjSum U:=inl_mem_disjSum.mpr I
  exact ⟨fun i=>z (.inl i),fun _ I=>Z _ (L _ I),
    fun _ I _ J B=>E _ (L _ I) _ (L _ J)
      ⟨Sum.inl_injective.ne B.1,B.2⟩⟩

theorem complete_split (hp:p.Prime) (S:Near.Split p a f V) :
    FullCount (p^a) 2 f V:=by
  suffices U:∀d:ℕ,V.card+d=p^a*2 → FullCount (p^a) 2 f V by
    exact U (p^a*2-V.card) (Nat.add_sub_of_le (bound_sum (Nat.pow_pos hp.pos) (limit S)))
  intro d J
  induction d generalizing ι with
  | zero=>
    refine ⟨Unit,fun _=>(0,0),∅,by simpa using J,?_⟩
    intro t c
    have X:=limit S t c
    have Y:=(short (t:=t) (c:=c) (Nat.pow_pos hp.pos) (limit S)).mt (by omega)
    rw [show pick _ _ _ (∅:Finset Unit)=∅ from filter_empty _,card_empty]
    omega
  | succ d ih=>
    obtain ⟨P,G⟩:=fill hp S (by omega)
    obtain ⟨κ,g,U,W,A⟩:=ih G (by rw [plus_card];omega)
    refine ⟨Option κ,extra g P,plus U,?_,?_⟩
    · rw [plus_card] at W ⊢
      omega
    intro t c
    have Z:=A t c
    rw [plus_pick] at Z ⊢
    omega

end Genuine

end Torus.Projection.Energy.Fill
