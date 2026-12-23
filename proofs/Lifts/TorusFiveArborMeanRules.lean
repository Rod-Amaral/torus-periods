import TorusFiveArborMeanLaw
namespace Torus.Compression.Repair.Prune
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain Torus.Chain.Divide
open Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority
open Torus.Compression.Pivot.Majority.Rays
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {i j l:ι}
variable {R T U V X Y W:ℤ} {z w:ℕ→ℤ} {e t:ℕ} {σ:ι→κ}

namespace Switch
variable {x y o i₀ j₀ v u:ℕ} {S A₁ B₁:ℤ} {π:ℕ→ℕ}

namespace View

namespace Mean
open scoped Pointwise
variable {A₀ B₀ C₀:Finset (ZMod p)} {q u₁ v₁ t₁:ZMod p} {i₁ j₁:ℕ}

variable {L Q:Form p}

def Clear (A B C:Finset (ZMod p)):Prop:=
  ∀x∈A,∀y∈B,∀z∈C,x+y+z≠0

def Rules (A B C:Finset (ZMod p)):Prop:=
  A.card+B.card+C.card≤p+1 ∧
  (A.card+B.card+C.card=p+1 → center A+center B+center C=0) ∧
  (A.card+B.card+C.card=3 → center A+center B+center C≠0)

theorem one (x:ZMod p):center {x}=x:=by simp [center]

theorem member_one (A:A₀.card=1) (X:q∈A₀):center A₀=q:=by
  obtain ⟨x,rfl⟩:=card_eq_one.mp A
  rw [mem_singleton] at X
  rw [one,X]

theorem two (A:A₀.card=2) (X:q∈A₀) (O:2<p):center A₀≠q:=by
  obtain ⟨x,y,N,rfl⟩:=card_eq_two.mp A
  have K:=cast_nonzero (by decide:0<2) O
  rw [center,show ({x,y}:Finset (ZMod p)).card=2 by simp [N],
    sum_pair N,Ne,div_eq_iff K,Nat.cast_ofNat]
  simp only [mem_insert,mem_singleton] at X
  rcases X with rfl|rfl <;>intro E <;>apply N
  · linear_combination -E
  linear_combination E

theorem tight_three (O:2<p) (A:A₀.Nonempty) (B:B₀.Nonempty) (C:C₀.Nonempty)
    (H:Clear A₀ B₀ C₀) (K:A₀.card+B₀.card+C₀.card=p+1):
    center A₀+center B₀+center C₀=0:=by
  have G:∀D∈[A₀,B₀,C₀],D.Nonempty:=by
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    exact ⟨A,B,C⟩
  have P:=card_pos.mpr A
  have Q:=card_pos.mpr B
  have R:=card_pos.mpr C
  have E:cost p [A₀,B₀,C₀]+2=p:=by simp only [cost];omega
  have N:(0:ZMod p)∉span p [A₀,B₀,C₀]:=by
    intro I
    obtain ⟨x,X,u,U,T⟩:=mem_add.mp I
    obtain ⟨y,Y,v,V,F⟩:=mem_add.mp U
    obtain ⟨z,Z,w,W,L⟩:=mem_add.mp V
    have D:w=0:=mem_singleton.mp W
    exact H x X y Y z Z (by rwa [←F,←L,D,add_zero,←add_assoc] at T)
  simpa only [centers,add_zero,←add_assoc] using boundary O _ G E N

theorem rules (O:2<p) (A:A₀.Nonempty) (B:B₀.Nonempty) (C:C₀.Nonempty)
    (H:Clear A₀ B₀ C₀):Rules A₀ B₀ C₀:=by
  refine ⟨Torus.Compression.Sums.sparse A B C H,tight_three O A B C H,?_⟩
  intro K
  have P:=card_pos.mpr A
  have Q:=card_pos.mpr B
  have R:=card_pos.mpr C
  obtain ⟨x,X⟩:=A
  obtain ⟨y,Y⟩:=B
  obtain ⟨z,Z⟩:=C
  rw [member_one (by omega:A₀.card=1) X,member_one (by omega:B₀.card=1) Y,
    member_one (by omega:C₀.card=1) Z]
  exact H _ X _ Y _ Z

end Mean

end View

end Switch

end Torus.Compression.Repair.Prune
