# A further equality case in the weak Foulkes multiset question

Let a multiset of size kb have an element u such that all entries different from u together number at most min(k,b). The number of unordered partitions into k blocks of size b equals the number into b blocks of size k. The exceptional entries can carry arbitrarily many distinct labels and arbitrary multiplicities.

Given a block partition, remove every u, then discard the resulting empty blocks. This leaves an unrestricted multiset partition of the exceptional entries into nonempty blocks. Conversely any such partition has at most min(k,b) blocks and each block has size at most min(k,b). Add enough empty blocks to reach k, then append copies of u to each block until its size is b. Exactly kb minus the number of exceptional entries copies of u have been appended. This is the unique inverse. Interchanging k and b gives the same unrestricted set and therefore the stated equality. The argument includes the all-u case.

The local Lean draft verifies multiple supporting identities but has not passed the full checker. No reduction or proof for this case is claimed as a submitted file. The previously checked two-label and marked-three-label results occur on the verified fourth fork branch.
