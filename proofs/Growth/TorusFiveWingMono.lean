import TorusFiveWingPrice
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

def Price (R:K→ℕ) := cost (R 0) (R 1) (R 2)
def Demand (R:K→ℕ) (x y:ℕ) := later (R 0) (R 1) (R 2) x y
def Refines (R S:K→ℕ) : Prop:=∀j,R j≤5 ∧ S j≤5 ∧ ∃v:Bool,pick (R j) v=S j

variable {R S:K→ℕ}
theorem decrease (H:Refines R S) (hx:x≤3) (hy:y≤3):
    Price R≤Price S ∧ Demand R x y≤Demand S x y:=by
  let X:Fin 4:=⟨x,by omega⟩
  let Y:Fin 4:=⟨y,by omega⟩
  let A (i:K):Type6:=⟨R i,Nat.lt_succ_iff.mpr (H i).1⟩
  let B (i:K):Type6:=⟨S i,Nat.lt_succ_iff.mpr (H i).2.1⟩
  have P (i:K) (a b:Type6):cost (A i) a b≤cost (B i) a b ∧
      later (A i) a b X Y ≤ later (B i) a b X Y:=by
    obtain ⟨v,V⟩:=(H i).2.2
    change cost (R i) a b≤cost (S i) a b ∧ later (R i) a b X Y≤later (S i) a b X Y
    rw [←V]
    cases v
    · exact allow (A i) a b X Y
    exact ⟨le_rfl,le_rfl⟩
  have p:=P 0 (A 1) (A 2)
  have q:=P 1 (A 2) (B 0)
  have r:=P 2 (B 0) (B 1)
  have u:=swap (B 0) (A 1) (A 2) X Y
  have v:=swap (B 1) (A 2) (B 0) X Y
  have w:=swap (B 2) (B 0) (B 1) X Y
  exact ⟨p.1.trans (u.1.le.trans (q.1.trans (v.1.le.trans (r.1.trans w.1.le)))),
    p.2.trans (u.2.le.trans (q.2.trans (v.2.le.trans (r.2.trans w.2.le))))⟩

theorem credit_for (H:∀j,R j≤5) (hx:x≤3) (hy:y≤3):
    Price R ≤ x+y+Demand R x y:=
  credit ⟨R 0,Nat.lt_succ_iff.mpr (H 0)⟩ ⟨R 1,Nat.lt_succ_iff.mpr (H 1)⟩
    ⟨R 2,Nat.lt_succ_iff.mpr (H 2)⟩ ⟨x,by omega⟩ ⟨y,by omega⟩

theorem more (n f g:ℕ) (e:n≤3) (v:f≤g):Eligible n g (top n f):=by
  simp only [Eligible,top,basic,alt]
  split_ifs <;> omega

theorem small (n f:ℕ) (h:n≤3):top n f≤5:=by
  unfold top basic alt
  split_ifs <;> omega

theorem below (A:∀j,M j 0+M j 1+M j 2≤3)
    (F:K→ℕ) (G:K→ℕ) (L:∀j,F j≤G j):
    let N j:=M j 0+M j 1+M j 2
    Refines (fun j=>top (N j) (G j)) (fun j=>top (N j) (F j)):=by
  intro N j
  exact ⟨small _ _ (A j),small _ _ (A j),Envelope.picks _ _ _ (more _ _ _ (A j) (L j)) (A j)⟩

#print axioms decrease

end Torus.Pencil.Fuse.Wing
