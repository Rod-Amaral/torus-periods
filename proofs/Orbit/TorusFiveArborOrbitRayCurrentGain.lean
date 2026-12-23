import TorusFiveArborOrbitRayCurrentLarge
namespace Torus.Duplex.Ridge.Current
open Finset
open scoped Classical
noncomputable section
variable {q k d n:ℕ} [Fact q.Prime]
local notation "K" => ZMod q
variable {S T:Finset (ZMod q)} {u v w a b c:ZMod q} {f g h:ZMod q→ZMod q}


variable {α:Type} {A:Finset α} {N:α→ℕ} {Z:α→Finset (ZMod q)}

theorem gain (D:Data A T N Z) (c:α→ZMod q) (L:α→Finset (ZMod q))
    (I:Set.InjOn c (↑A))
    (U:∀l∈A,c l≠0) (V:∀l∈A,c l≠1)
    (J:∀u,(A.filter (fun l=>u∈L l)).card≤2)
    (E:∀l∈A,N l=2→∃v∈L l,Z l⊆T.image (hom v (c l)) ∪ T.image (hom v (1-c l))):
    q*q≤4000*lost A Z:=by
  by_contra! h
  let B:=core A N Z
  have P:B⊆A:=fun _ I=>(mem_filter.mp (mem_filter.mp I).1).1
  have G:=large D h
  have M:∀l∈B,∃v∈L l,Z l⊆T.image (hom v (c l)) ∪ T.image (hom v (1-c l)):=
    fun l I=>E l (P I) (mem_filter.mp I).2
  choose! v H W using M
  obtain ⟨H₁,H₂⟩:=split D h
  apply spectral (fun l=>(1-c l)/c l) v H₁ H₂ G
  · have R:2<B.card:=by have :=D.big;change 4*q≤5*B.card at G;omega
    obtain ⟨i,X⟩:=card_pos.mp (show 0<B.card by omega)
    by_contra! Q
    have Y:B⊆A.filter (fun l=>v i∈L l):=
      fun l b=>mem_filter.mpr ⟨P b,by rw [Q i X l b]; exact H l b⟩
    exact R.not_ge ((card_le_card Y).trans (J _))
  · intro l b j d e
    exact I (P b) (P d) (ratio_inj (U _ (P b)) (U _ (P d)) e)
  intro x X
  have F:=card_add_card_compl T
  rw [ZMod.card] at F
  exact reverse (U _ (P X)) (V _ (P X)) (by omega)
    (mem_filter.mp (mem_filter.mp X).1).2 (W _ X)

end
end Torus.Duplex.Ridge.Current
