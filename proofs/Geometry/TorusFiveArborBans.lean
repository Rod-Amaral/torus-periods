import TorusFiveArborOrdinary
import TorusFiveArborPool
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

def digits6 (n:ℕ):Vec:=(n/100,n/10%10,n%10)
theorem listed6 {R:K→ℕ} (H:LegalRows R M):arrangementOf R=digits6 (classOf R):=by
  have E:∀a b c:Fin 8, (low3 a.val b.val c.val,mid3 a.val b.val c.val,high3 a.val b.val c.val)=
    digits6 (key a.val b.val c.val):=by decide +kernel
  exact E ⟨_,H.small 0⟩ ⟨_,H.small 1⟩ ⟨_,H.small 2⟩

def banned6 (g x y m:ℕ):Prop :=
  let v:=digits6 g
  ∀a∈Wing.available v.1,∀b∈Wing.available v.2.1,∀c∈Wing.available v.2.2,
    ¬fitsRow (trio a b c) x y m id ∧ ¬fitsRow (trio a b c) y x m id
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 8192

instance (g x y m:ℕ):Decidable (banned6 g x y m):=by unfold banned6;dsimp only;infer_instance

def bans6 : List (ℕ×ℕ×ℕ×ℕ) := [(666,4,9,48),(333,8,8,41),(133,5,8,44),(133,8,9,35),(333,9,9,32),(333,8,9,38),(333,5,8,47)]
theorem bansRight : ∀a∈bans6,banned6 a.1 a.2.1 a.2.2.1 a.2.2.2:=by decide +kernel

theorem banRule {R:K→ℕ} {m:ℕ} (Q:banned6 (classOf R) x y m)
    (H:LegalRows R M) (W:fitsRow M x y m id):False:=by
  have P {i:K} {a:ℕ} (U:R i=a):encode (M i)∈Wing.available a:=by
    subst a;exact Wing.contains (H i)
  obtain ⟨i,U,⟨V,Z⟩|⟨V,Z⟩⟩:=arrangementOf.order R _ (listed6 H)
  · have E:=Q _ (P U) _ (P V) _ (P Z)
    rw [in_order] at E
    exact E.1 (W.rotate i)
  have E:=Q _ (P U) _ (P V) _ (P Z)
  rw [reverse_order] at E
  exact E.2 (W.invert i)

def pass6 (g x y m:ℕ):Prop:=∀a∈bans6,g=a.1 →
  ¬(m≤a.2.2.2 ∧ ((x≤a.2.1 ∧ y≤a.2.2.1) ∨ (x≤a.2.2.1 ∧ y≤a.2.1)))
instance (g x y m:ℕ):Decidable (pass6 g x y m):=by unfold pass6;infer_instance

theorem passRule {R:K→ℕ} {m:ℕ} (H:LegalRows R (layout z C h p d))
    (W:fitsRow (layout z C h p d) x y m id):pass6 (classOf R) x y m:=by
  rintro a A E ⟨S,G⟩
  have B:=bansRight a A
  rw [←E] at B
  obtain ⟨U,V⟩:=(by decide:∀a∈bans6,a.2.1≤9 ∧ a.2.2.1≤9) a A
  rcases G with ⟨X,Y⟩|⟨X,Y⟩
  · exact banRule B H (relaxRow W X Y U V S)
  exact banRule (fun _ x _ y _ z=>(B _ x _ y _ z).symm) H (relaxRow W X Y V U S)

#print axioms passRule

end Torus.Pencil.Fuse.Arbor
