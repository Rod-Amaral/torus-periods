import TorusFiveEnvCount
namespace Torus.Pencil.Fuse.Envelope
open Finset

variable {i j k v w r:K} {a b c:Letter} {M:Map'} {C:K→ℕ}

open Torus.Tree
variable {p q:ℤ} {z:ℕ→ℤ} {h l m u t:K} {x y:ℕ}

theorem multi_form : ∀a:Letter,∀u:K, kind a=3 ∨ kind a=5 →
    ∃v w:K,v≠w ∧ form a (v-u)>0 ∧ form a (w-u)=qty a-1:=by decide +kernel

theorem split_needs (cap:FitsSlots 3 4 4 z) (H:Profile (matrix z h i p) j a)
    (A:kind a=3 ∨ kind a=5):qty a-1≤free z h i p j:=by
  obtain ⟨u,F⟩:=H
  obtain ⟨v,w,n,B,D⟩:=multi_form a u A
  rw [←F] at B D
  obtain ⟨k,X⟩:=card_pos.mp B
  by_cases L:1<qty a-1
  · obtain ⟨l,Y,m,Z,ne⟩:=one_lt_card.mp (D.symm ▸ L : 1<matrix z h i p j w)
    obtain ⟨b,U,P⟩:=split_edge X Y (unequal X Y n) n
    obtain ⟨c,V,Q⟩:=split_edge X Z (unequal X Z n) n
    have T:=one_edge cap ne P Q (by tauto)
    have W:=clear cap X P U
    have J:=clear cap X Q V
    have R:qty a≤3:=by unfold qty;split_ifs <;> omega
    unfold free
    rcases digits b with rfl|rfl|rfl <;> rcases digits c with rfl|rfl|rfl <;>
      first | contradiction | rw [W,J];simp;omega
  · by_cases S:qty a-1=0
    · omega
    obtain ⟨l,Y⟩:=card_pos.mp (show 0<matrix z h i p j w by omega)
    obtain ⟨b,U,P⟩:=split_edge X Y (unequal X Y n) n
    have W:=clear cap X P U
    unfold free
    rcases digits b with rfl|rfl|rfl
    · contradiction
    · rw [W];simp;omega
    · rw [W];simp;omega

def basic (n:ℕ) : ℕ:=if n=3 then 4 else n
def alt (n f:ℕ) : ℕ:=if n≥2 ∧ n-1≤f then 1 else 0
def Eligible (n f e:ℕ) : Prop:=basic n≤e ∧ e≤basic n+alt n f

theorem allowed_form : ∀a:Letter,
    (kind a=3 ∨ kind a=5) ∨ (basic (qty a)=kind a):=by decide +kernel
theorem alternative : ∀a:Letter,kind a=3 ∨ kind a=5 →
    2≤qty a ∧ basic (qty a)+1=kind a:=by decide +kernel

theorem eligible (cap:FitsSlots 3 4 4 z) (H:Profile (matrix z h i p) j a) :
    Eligible (tally z h i p j) (free z h i p j) (kind a):=by
  rw [how_many H]
  unfold Eligible
  rcases allowed_form a with E|E
  · obtain ⟨L,R⟩:=alternative a E
    rw [alt,ite_eq_left ⟨L,split_needs cap H E⟩]
    omega
  · omega

#print axioms eligible

end Torus.Pencil.Fuse.Envelope
