import TorusFiveArborOrbitRayJetSmooth

namespace Torus.OrbitRay.Jet
open Finset Polynomial
open scoped Classical
noncomputable section

variable {K:Type} [Field K] {F G H:Plane K} {u v w:Power} {m n d e:ℕ}

variable {I:Type} [Fintype I] {t z:I→K} {i j k:I} {p:ℕ}

def slope (t z:I→K) (i j:I):K:=(z i-z j)/(t i-t j)

omit [Fintype I] in
theorem slope_flip (t z:I→K) (i j:I):slope t z j i=slope t z i j:=by
  rw [slope,slope,←neg_sub (z i),←neg_sub (t i),neg_div_neg_eq]

structure Cloud (t z:I→K):Prop where
  inj:Function.Injective t
  sec:∀i,Set.InjOn (slope t z i) ↑(univ.erase i)

theorem Cloud.ident (A:Cloud t z) (E:i≠j):z i-z j=(t i-t j)*slope t z i j:=by
  rw [slope,mul_div_cancel₀ _ (sub_ne_zero.mpr (A.inj.ne E))]

theorem Cloud.matching (A:Cloud t z) (E:i≠j):
    z i-t i*slope t z i j=z j-t j*slope t z i j:=by
  linear_combination A.ident E

theorem Cloud.ratio (A:Cloud t z) (E:i≠j) (H:k≠i) (V:k≠j):
    (slope t z i j-slope t z i k)*(t i-t k)=
    (slope t z i j-slope t z j k)*(t j-t k):=by
  linear_combination -(A.ident E)+(A.ident H.symm)-(A.ident V.symm)

def secants (t z:I→K) (i:I):Finset K:=(univ.erase i).image (slope t z i)

def cross (t:I→K) (i:I):K:=∏k∈univ.erase i,(t i-t k)

theorem Cloud.cross_ne (A:Cloud t z) (i:I):cross t i≠0:=by
  apply prod_ne_zero_iff.mpr
  intro k H
  exact sub_ne_zero.mpr (A.inj.ne (mem_erase.mp H).1.symm)

theorem Cloud.mem_sec (E:i≠j):slope t z i j∈secants t z i:=
  mem_image.mpr ⟨j,mem_erase.mpr ⟨E.symm,mem_univ _⟩,rfl⟩

theorem Cloud.sec_erase (A:Cloud t z) (E:i≠j):
    (secants t z i).erase (slope t z i j)=
    ((univ.erase i).erase j).image (slope t z i):=by
  ext s
  constructor
  · intro h
    obtain ⟨n,M⟩:=mem_erase.mp h
    obtain ⟨k,B,rfl⟩:=mem_image.mp M
    exact mem_image.mpr ⟨k,mem_erase.mpr ⟨fun e=>n (by rw [e]),B⟩,rfl⟩
  intro h
  obtain ⟨k,B,rfl⟩:=mem_image.mp h
  obtain ⟨n,C⟩:=mem_erase.mp B
  exact mem_erase.mpr ⟨fun e=>n (A.sec i C (mem_erase.mpr ⟨E.symm,mem_univ _⟩) e),
    mem_image.mpr ⟨k,C,rfl⟩⟩

def others (t z:I→K) (i:I) (s:K):K:=∏u∈(secants t z i).erase s,(s-u)

theorem Cloud.shield (A:Cloud t z) (E:i≠j):
    others t z i (slope t z i j)*cross t i=
    (∏k∈(univ.erase i).erase j,
      ((slope t z i j-slope t z i k)*(t i-t k)))*(t i-t j):=by
  rw [others,A.sec_erase E,prod_image ((A.sec i).mono (coe_subset.mpr (erase_subset ..))),
    prod_mul_distrib,mul_assoc,prod_erase_mul _ (fun k=>t i-t k)
      (mem_erase.mpr ⟨E.symm,mem_univ _⟩)]
  rfl

theorem Cloud.pair (A:Cloud t z) (E:i≠j):
    others t z i (slope t z i j)*cross t i=
    -(others t z j (slope t z i j)*cross t j):=by
  have B:=A.shield E.symm
  rw [slope_flip t z i j,erase_right_comm,←neg_sub (t i)] at B
  rw [A.shield E,B,mul_neg,neg_neg]
  congr 1
  apply prod_congr rfl
  intro k H
  exact A.ratio E (mem_erase.mp (mem_erase.mp H).2).1 (mem_erase.mp H).1

end
end Torus.OrbitRay.Jet
