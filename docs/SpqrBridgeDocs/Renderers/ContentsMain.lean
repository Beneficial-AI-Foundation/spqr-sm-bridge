import SecureMessagingDocs.Render
import SpqrBridgeDocs.Contents

def main (args : List String) : IO UInt32 :=
  SecureMessagingDocs.renderManual (%doc SpqrBridgeDocs.Contents) args
