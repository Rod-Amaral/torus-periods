import TorusFiveWingLines
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

abbrev Vec:=ℕ×ℕ×ℕ
def triple (a b c:ℕ) (u:K) := if u=0 then a else if u=1 then b else c
def row (v:Vec):K→ℕ:=triple v.1 v.2.1 v.2.2
def encode (f:K→ℕ):Vec:=(f 0,f 1,f 2)
def sixOrders (a b c:ℕ) : List Vec :=
   [(a,b,c),(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a)]
def threeOrders (a b:ℕ) : List Vec := [(a,a,b),(a,b,a),(b,a,a)]

theorem ordered (a b c:ℕ):(a,b,c)∈sixOrders (low3 a b c) (mid3 a b c) (high3 a b c):=by
  simp only [sixOrders,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  unfold mid3 low3 high3
  rcases le_total a b with h|h
  · rcases le_total b c with f|f
    · left;omega
    rcases le_total a c with g|g
    · right;left;omega
    right;right;right;left;omega
  rcases le_total a c with f|f
  · right;right;left;omega
  rcases le_total b c with g|g
  · right;right;right;right;left;omega
  right;right;right;right;right;omega

theorem repeatedOrders (a b:ℕ) {v:Vec} (H:v∈sixOrders a a b ∨ v∈sixOrders b a a):
    v∈threeOrders a b:=by
  simp [sixOrders,threeOrders] at H ⊢
  tauto

theorem decode (f:K→ℕ):row (encode f)=f:=by
  funext u
  rcases digits u with rfl|rfl|rfl <;> rfl

def available (t:ℕ):List Vec:=
   match t with
   | 0 => [(0,0,0)]
   | 1 => threeOrders 0 4
   | 2 => threeOrders 0 5
   | 3 => threeOrders 0 44
   | 4 => threeOrders 0 44 ++ threeOrders 4 0
   | 5 => threeOrders 0 55 ++ threeOrders 4 0
   | 6 => sixOrders 0 111 222 ++ sixOrders 0 112 122
   | 7 => sixOrders 0 111 222 ++ sixOrders 0 112 122 ++ sixOrders 1 11 233 ++ sixOrders 1 22 112
   | _ => []

set_option maxHeartbeats 1600000
theorem available_for {t a b c:ℕ} {v:Vec} (H:catalog t a b c=true)
    (G:v∈sixOrders a b c):v∈available t:=by
  unfold catalog at H
  split at H <;> try simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at H
  · obtain ⟨⟨rfl,rfl⟩,rfl⟩:=H
    simpa [available,sixOrders] using G
  · obtain ⟨⟨rfl,rfl⟩,rfl⟩:=H;exact repeatedOrders _ _ (.inl G)
  · obtain ⟨⟨rfl,rfl⟩,rfl⟩:=H;exact repeatedOrders _ _ (.inl G)
  · obtain ⟨⟨rfl,rfl⟩,rfl⟩:=H;exact repeatedOrders _ _ (.inl G)
  · rcases H with ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact List.mem_append_left _ (repeatedOrders _ _ (.inl G))
    exact List.mem_append_right _ (repeatedOrders _ _ (.inr G))
  · rcases H with ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact List.mem_append_left _ (repeatedOrders _ _ (.inl G))
    exact List.mem_append_right _ (repeatedOrders _ _ (.inr G))
  · rcases H with ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;> simp only [available,List.mem_append] <;> tauto
  · rcases H with ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;>
      simp only [available,List.mem_append] <;> tauto
  contradiction

theorem contains {t:ℕ} {f:K→ℕ} (H:registered t f=true):encode f∈available t:=
   available_for H (ordered _ _ _)

#print axioms contains

end Torus.Pencil.Fuse.Wing
