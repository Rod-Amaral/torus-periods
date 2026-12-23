import TorusFiveArborMeanMoments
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

theorem point_data (q:ZMod p):Data {q} (atPoint q) 0 q:=by
  refine ⟨fun _ _ K=>K _ (mem_singleton_self _),by intro j J;omega,?_,?_⟩ <;>
    simp [moment,atPoint]

theorem fermat (A:Data A₀ L r u₁) (K:0<r) (Z:0∉A₀):moment L (p-1)=0:=by
  rw [←A.small 0 K]
  apply A.loc
  intro x X
  rw [pow_zero]
  exact ZMod.pow_card_sub_one_eq_one (fun V=>Z (V ▸ X))

theorem full (A:Data A₀ L r u₁) (R:r+1=p) (q:ZMod p):q∈A₀:=by
  have B:=joined A (point_data (-q)) (by omega)
  by_contra G
  have V:0∉A₀+({-q}:Finset (ZMod p)):=by
    intro N
    obtain ⟨x,X,y,Y,T⟩:=mem_add.mp N
    rw [mem_singleton] at Y
    rw [Y,←sub_eq_add_neg,sub_eq_zero] at T
    exact G (T ▸ X)
  have :=(prime p).one_lt
  exact B.first (by rw [show r+0=p-1 by omega];exact fermat B (by omega) V)

theorem tight_zero (O:2<p) (A:Data A₀ L r u₁) (R:r+2=p) (Z:0∉A₀):u₁=0:=by
  have E:=fermat A (by omega) Z
  rw [show p-1=r+1 by omega,A.second] at E
  have C:=cast_nonzero (by omega:0<r+1) (by omega:r+1<p)
  exact (mul_eq_zero.mp ((mul_eq_zero.mp E).resolve_right A.first)).resolve_left C

theorem tight (O:2<p) (A:Data A₀ L r u₁) (R:r+2=p) (Z:q∉A₀):u₁=q:=by
  have B:=joined A (point_data (-q)) (by omega)
  apply sub_eq_zero.mp
  rw [sub_eq_add_neg]
  apply tight_zero O B (by omega)
  intro N
  obtain ⟨x,X,y,Y,T⟩:=mem_add.mp N
  rw [mem_singleton] at Y
  rw [Y,←sub_eq_add_neg,sub_eq_zero] at T
  exact Z (T ▸ X)

def span (p:ℕ) : List (Finset (ZMod p))→Finset (ZMod p)
  | []=>{0}
  | A::As=>A+span p As

def cost (p:ℕ) : List (Finset (ZMod p))→ℕ
  | []=>0
  | A::As=>A.card-1+cost p As

noncomputable def centers (p:ℕ) [Fact p.Prime] : List (Finset (ZMod p))→ZMod p
  | []=>0
  | A::As=>center A+centers p As

theorem combine (As:List (Finset (ZMod p))) (G:∀A∈As,A.Nonempty) (M:cost p As+1<p):
    ∃L:Form p,Data (span p As) L (cost p As) (centers p As):=by
  induction As with
  | nil=>exact ⟨_,point_data _⟩
  | cons A As ih=>
    rw [cost] at M
    have B:=card_pos.mpr (G A (List.mem_cons_self ..))
    obtain ⟨L,V⟩:=data (A₀:=A) (r:=A.card-1) (by omega) (by omega)
    obtain ⟨Q,H⟩:=ih (fun _ I=>G _ (List.mem_cons_of_mem _ I)) (by omega)
    exact ⟨_,joined V H (by omega)⟩

theorem boundary (O:2<p) (As:List (Finset (ZMod p))) (G:∀A∈As,A.Nonempty)
    (M:cost p As+2=p) (Z:q∉span p As):centers p As=q:=by
  obtain ⟨_,A⟩:=combine As G (by omega)
  exact tight O A M Z

end Mean

end View

end Switch

end Torus.Compression.Repair.Prune
