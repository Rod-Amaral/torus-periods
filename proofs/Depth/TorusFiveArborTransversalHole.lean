import TorusFiveArborTransversalFiber
namespace Torus.Pencil.Arbor.Depth.Transversal
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
open Torus.Pencil.Arbor.Depth.Trine
open Torus.Pencil.Arbor.Depth.Halves
variable {p s : ℕ} [Fact p.Prime] {U : Finset ℕ}
open Torus.Pencil.Arbor.Depth.Sector
open Torus.Shear

theorem projected_even {g:ℕ→ℤ} (S:U⊆range (p^(a+1)))
    (G:∀x∈U,Full p (a+1) b D z x)
    (H:Free p (a+1) (p^n) z) (J:n≤a+1+(b+D+1))
    (Q:Closed p (a+1) D z U) (E:∀x∈U,∀y∈U,z y-z x=(p:ℤ)^D*(g y-g x)):
    AllEven p (a+1) U g:=by
  intro t l c
  obtain ⟨j,W,u,T,V,R⟩:=decompose t.isLt b
  apply partner_even (Subset.trans (filter_subset _ _) S)
    (fun x X=>G x (mem_filter.mp X).1) H J W T R
  intro x X y Y K
  obtain ⟨X,Z⟩:=mem_filter.mp X
  have B:fits p (a+1) D t.val ((y:ℤ)-x) (z y-z x):=by
    rw [V];exact reduce_fit K.2
  exact mem_filter.mpr (pass Q E X Y Z B)

theorem deficit {g:ℕ→ℤ} (P:2<p) (S:U⊆range (p^(a+1))) (X:x∈U)
    (H:Free p (a+1) (p^n) z) (J:n≤a+1+(b+D+1))
    (Q:Closed p (a+1) D z U) (E:∀x∈U,∀y∈U,z y-z x=(p:ℤ)^D*(g y-g x)):
    ∃y∈U,¬Full p (a+1) b D z y:=by
  by_contra! L
  exact impossible S X P (projected_even S L H J Q E)

theorem hole (P:2<p) (H:Free p (a+1) (p^n) z) (J:n≤a+1+(b+D+1))
    (X:x<p^(a+1)):
    ∃y<p^(a+1),(p:ℤ)^D∣z y-z x ∧ ¬Full p (a+1) b D z y:=by
  let V:=(range (p^(a+1))).filter fun y=>(p:ℤ)^D∣z y-z x
  have K:x∈V:=mem_filter.mpr ⟨mem_range.mpr X,by simp⟩
  have Q:Closed p (a+1) D z V:=by
    intro u U y Y E
    apply mem_filter.mpr
    refine ⟨mem_range.mpr Y,?_⟩
    simpa only [sub_add_sub_cancel] using dvd_add E (mem_filter.mp U).2
  have R (u:ℕ) (U:u∈V):∃w:ℤ,z u-z x=(p:ℤ)^D*w:=(mem_filter.mp U).2
  choose! g L using R
  have E (u:ℕ) (U:u∈V) (v:ℕ) (I:v∈V):z v-z u=(p:ℤ)^D*(g v-g u):=by
    rw [mul_sub,←L v I,←L u U,sub_sub_sub_cancel_right]
  obtain ⟨y,Y,N⟩:=deficit P (filter_subset _ _) K H J Q E
  obtain ⟨Z,B⟩:=mem_filter.mp Y
  exact ⟨y,mem_range.mp Z,B,N⟩
end Torus.Pencil.Arbor.Depth.Transversal
