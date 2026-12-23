import TorusFiveWingRows
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

def shiftRows (M:Map') (i:K):Map':=fun j=>M (i+j)
theorem cyclic (H:within M x y) (i:K):within (shiftRows M i) x y:=by
  intro j u
  simpa only [shiftRows,loadMap,beam,add_assoc,add_sub_assoc] using H (i+j) u

def layout (R:K→ℕ) (a b:ℕ):Prop :=
  ∃i:K,R i=a ∧ R (i+1)=b ∧ R (i-1)=b
instance (R:K→ℕ) (a b:ℕ):Decidable (layout R a b):=by unfold layout;infer_instance

variable {R:K→ℕ}
def LegalRows (R:K→ℕ) (M:Map'):Prop:=∀i:K,registered (R i) (M i)=true

theorem LegalRows.small (H:LegalRows R M) (i:K):R i<8:=by
  have P:=H i
  unfold registered sortCode catalog at P
  split at P <;> first | contradiction | omega

theorem LegalRows.fit (H:LegalRows R M) (i u:K):points (M i u)≤6:=by
  have test:∀t:Fin 8,∀v∈available t,∀u:K,points (row v u)≤6:=by decide +kernel
  have V:=test ⟨_,H.small i⟩ _ (contains (H i)) u
  rwa [decode] at V

theorem LegalRows.twenty_seven (H:LegalRows R M) (W:classOf R=777):
    (∑i:K,∑u:K,points (M i u))=27:=by
  have test:∀v∈available 7,points v.1+points v.2.1+points v.2.2=9:=by decide +kernel
  have big:=show ∀a b c:Fin 8,key a b c=777 → a.val=7 ∧ b.val=7 ∧ c.val=7 by decide +kernel
  let f (i:K):Fin 8:=⟨_,H.small i⟩
  have B:R 0=7 ∧ R 1=7 ∧ R 2=7:=big (f 0) (f 1) (f 2) W
  have E (i:K) (V:R i=7):(∑u:K,points (M i u))=9:=by
    rw [sum3 _ 0,zero_add,show (0:K)-1=2 by decide]
    exact test (encode (M i)) (V ▸ contains (H i))
  rw [sum3 _ 0,zero_add,show (0:K)-1=2 by decide,E _ B.1,E _ B.2.1,E _ B.2.2]

theorem LegalRows.options (H:LegalRows R M) {a b:ℕ} (T:layout R a b):
    ∃i:K,encode (M i)∈available a ∧ encode (M (i+1))∈available b ∧
       encode (M (i-1))∈available b:=by
  obtain ⟨i,P,Q,J⟩:=T
  exact ⟨i,P ▸ contains (H i),Q ▸ contains (H _),J ▸ contains (H _)⟩

#print axioms LegalRows.fit

end Torus.Pencil.Fuse.Wing
